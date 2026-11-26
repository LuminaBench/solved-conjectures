#!/usr/bin/env python3
"""Build the GitHub catalog from the deposited papers, without network access."""
import hashlib
import html
import io
import math
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from datetime import date
from urllib.parse import unquote, urlsplit

from PIL import Image, ImageDraw, ImageFilter, ImageFont, ImageOps

PUBLIC_BYLINE = "LuminaBench"
ROOT = Path(__file__).resolve().parents[1]
FILES = ("Proof.lean", "paper.tex", "paper.pdf", "verify.py", "verification.txt")
THEMES = ("dark", "light")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PALETTE = {"dark": ("#161d26", "#485463"), "light": ("#ebeff3", "#c6ced7")}


def read_entries():
    entries = []
    for directory in sorted((ROOT / "solves").iterdir()):
        if not directory.is_dir() or directory.name.startswith("."):
            continue
        m = json.loads((directory / "meta.json").read_text(encoding="utf-8"))
        for key in ("slug", "title", "short_title", "arxiv_id", "arxiv_url", "original_authors",
                    "original_paper_title", "result_type", "plain_english_summary", "main_theorem_name",
                    "lean_version", "verified_date", "statement_markdown", "check_summary", "mathlib_revision"):
            if not m.get(key):
                raise ValueError(f"{directory.name}: missing {key} in meta.json")
        if m["slug"] != directory.name or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", m["slug"]):
            raise ValueError(f"{directory.name}: invalid slug")
        if not isinstance(m["axioms"], list) or set(m["axioms"]) - AXIOMS:
            raise ValueError(f"{directory.name}: unexpected axiom metadata")
        if not isinstance(m["original_authors"], list) or not all(isinstance(x, str) for x in m["original_authors"]):
            raise ValueError(f"{directory.name}: original_authors must be a list of names")
        if m["arxiv_url"] != "https://arxiv.org/abs/" + m["arxiv_id"]:
            raise ValueError(f"{directory.name}: arXiv ID and URL differ")
        for name in FILES:
            if not (directory / name).is_file() or (directory / name).stat().st_size == 0:
                raise ValueError(f"{directory.name}: missing or empty {name}")
        proof = (directory / "Proof.lean").read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|sorryAx)\b", proof):
            raise ValueError(f"{directory.name}: unfinished Lean proof")
        if "#print axioms " + m["main_theorem_name"] not in proof:
            raise ValueError(f"{directory.name}: missing axiom check for main theorem")
        transcript = (directory / "verification.txt").read_text(encoding="utf-8")
        for name in ("Proof.lean", "verify.py"):
            digest = hashlib.sha256((directory / name).read_bytes()).hexdigest()
            line = rf"^{re.escape(name)} SHA256 {digest}[ \t]*$"
            if not re.search(line, transcript, re.MULTILINE):
                raise ValueError(f"{directory.name}: verification.txt does not attest to the current {name}")
        entries.append(m)
    if not entries:
        raise ValueError("No solves found")
    return sorted(entries, key=lambda m: (-date.fromisoformat(m["verified_date"]).toordinal(), m["arxiv_id"]))


def paper_on_canvas(canvas, page, box, radius, shadow):
    page = ImageOps.contain(page, box[2:], Image.Resampling.LANCZOS)
    x = box[0] + (box[2] - page.width) // 2
    y = box[1] + (box[3] - page.height) // 2
    box = (x, y, x + page.width - 1, y + page.height - 1)
    blur, offset, alpha = shadow
    shade = Image.new("RGBA", canvas.size)
    ImageDraw.Draw(shade).rounded_rectangle((x, y + offset, box[2], box[3] + offset), radius, fill=(0, 0, 0, alpha))
    canvas.alpha_composite(shade.filter(ImageFilter.GaussianBlur(blur)))
    mask = Image.new("L", page.size)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, page.width - 1, page.height - 1), radius, fill=255)
    canvas.paste(page, (x, y), mask)
    ImageDraw.Draw(canvas).rounded_rectangle(box, radius, outline="#c7cdd1", width=1)


def public_first_page(pdf):
    """Render the published page and substitute the catalog byline in the raster only."""
    layout = ET.fromstring(subprocess.check_output(
        ["pdftotext", "-f", "1", "-l", "1", "-bbox-layout", str(pdf), "-"]))
    page = layout.find(".//{*}page")
    author = layout.find(".//{*}meta[@name='Author']")
    if page is None or author is None or not author.get("content", "").strip():
        raise ValueError(f"{pdf.parent.name}: preview needs first-page text and PDF author metadata")
    name = author.get("content").casefold().split()
    png = subprocess.check_output(
        ["pdftoppm", "-f", "1", "-l", "1", "-singlefile", "-r", "190", "-png", str(pdf)])
    with Image.open(io.BytesIO(png)) as image:
        raster = image.convert("RGB")
    sx = raster.width / float(page.get("width"))
    sy = raster.height / float(page.get("height"))
    draw = ImageDraw.Draw(raster)
    found = False
    for line in page.iterfind(".//{*}line"):
        words = line.findall("{*}word")
        tokens = [(word.text or "").casefold() for word in words]
        for i in range(len(words) - len(name) + 1):
            if tokens[i:i + len(name)] != name:
                continue
            byline = words[i:i + len(name)]
            left = math.floor(min(float(w.get("xMin")) for w in byline) * sx) - 2
            right = math.ceil(max(float(w.get("xMax")) for w in byline) * sx) + 2
            top = math.floor(min(float(w.get("yMin")) for w in byline) * sy) - 2
            bottom = math.ceil(max(float(w.get("yMax")) for w in byline) * sy) + 2
            draw.rectangle((left, top, right, bottom), fill="white")
            face = font("serif", round((bottom - top) * 0.86))
            center = ((left + right) / 2, (top + bottom) / 2)
            draw.text(center, PUBLIC_BYLINE, font=face, anchor="mm", fill="black")
            found = True
    if not found:
        raise ValueError(f"{pdf.parent.name}: could not locate the author byline for the public preview")
    return raster


def render_cards(stage, entries):
    pages = []
    for m in entries:
        slug = m["slug"]
        page = public_first_page(ROOT / "solves" / slug / "paper.pdf")
        if len(pages) < 2:
            pages.append(ImageOps.contain(page, (560, 820), Image.Resampling.LANCZOS))
        for theme, (bg, border) in PALETTE.items():
            canvas = Image.new("RGBA", (1250, 1580), bg)
            ImageDraw.Draw(canvas).rounded_rectangle((1, 1, 1248, 1578), 25, outline=border, width=2)
            paper_on_canvas(canvas, page, (85, 74, 1080, 1420), 9, (23, 15, 95 if theme == "dark" else 52))
            dest = stage / "assets" / "papers" / f"{slug}-card-{theme}.png"
            dest.parent.mkdir(exist_ok=True, parents=True)
            canvas.convert("RGB").save(dest, optimize=True)
    return pages


def font(family, size):
    names = {"serif": ("Georgia.ttf", "LiberationSerif-Regular.ttf", "DejaVuSerif.ttf"),
             "sans": ("Arial.ttf", "LiberationSans-Regular.ttf", "DejaVuSans.ttf")}
    for name in names[family]:
        try:
            return ImageFont.truetype(name, size)
        except OSError:
            continue
    raise ValueError("A serif and sans font are required for the social image (Georgia/Arial, Liberation or DejaVu).")


def social_preview(stage, previews):
    scale = 2
    canvas = Image.new("RGBA", (1280 * scale, 640 * scale), "#0d1117")
    draw = ImageDraw.Draw(canvas)
    def word(x, y, content, family, size, color, max_width):
        face = font(family, size * scale)
        while face.getlength(content) > max_width * scale:
            size -= 1
            face = font(family, size * scale)
        draw.text((x*scale, y*scale), content, font=face, fill=color, anchor="lt")
    draw.line((118, 128, 227, 128), fill="#8cb5ff", width=4)
    word(58, 135, "LuminaBench /", "sans", 33, "#b8c6d5", 590)
    word(54, 200, "solved-conjectures", "serif", 76, "#f8fafc", 604)
    word(59, 347, PUBLIC_BYLINE, "sans", 27, "#f0f3f7", 590)
    word(59, 393, "GPT-6.2 Astra & Gemini 4 Neon", "sans", 23, "#bcc9d6", 590)
    draw.line((118, 992, 1224, 992), fill="#364351", width=2)
    draw.ellipse((118, 1068, 136, 1086), fill="#8cb5ff")
    word(81, 531, "Lean 4 Kernel Verified · Zero Sorry", "sans", 23, "#e6edf5", 545)
    for i, page in enumerate(previews):
        x = (690 + i*264) if len(previews) == 2 else 812
        y = 115 + i*61
        paper_on_canvas(canvas, page, (x*scale, y*scale, 250*scale, 365*scale), 6, (16, 14, 130))
    canvas.convert("RGB").resize((1280,640), Image.Resampling.LANCZOS).save(stage / "assets/social-preview.png", optimize=True)


def picture(base, ext, alt):
    return (f'<picture><source media="(prefers-color-scheme: dark)" srcset="{base}-dark.{ext}">'
            f'<source media="(prefers-color-scheme: light)" srcset="{base}-light.{ext}">'
            f'<img src="{base}-light.{ext}" alt="{html.escape(alt, quote=True)}" width="100%"></picture>')


def figure_available(stage, m):
    slug = m["slug"]
    supplied = [ROOT / "solves" / slug / f"figure-{t}.svg" for t in THEMES]
    target = [Path("assets/figures") / f"{slug}-{t}.svg" for t in THEMES]
    if any(p.exists() for p in supplied):
        if not all(p.is_file() for p in supplied):
            raise ValueError(f"{slug}: supply both figure themes")
        for src, dest in zip(supplied, target):
            (stage / dest).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, stage / dest)
    states = [(stage / dest).is_file() or (ROOT / dest).is_file() for dest in target]
    if any(states) and not all(states):
        raise ValueError(f"{slug}: missing figure theme")
    if all(states) and not m.get("figure_caption"):
        raise ValueError(f"{slug}: supply an accessible figure caption")
    return all(states)


def two_columns(cells):
    rows = []
    for i in range(0, len(cells), 2):
        row = [f'<td width="50%" valign="top">{cell}</td>' for cell in cells[i:i+2]]
        if len(row) == 1:
            row.append('<td width="50%"></td>')
        rows.append("<tr>\n" + "\n".join(row) + "\n</tr>")
    return "<table>\n" + "\n".join(rows) + "\n</table>"


def row_artifacts(prefix):
    return " · ".join(f"[{label}]({prefix}{name})" for label, name in
                     (("PDF", "paper.pdf"), ("Lean", "Proof.lean"), ("Python", "verify.py"), ("Audit", "verification.txt")))


def root_readme(entries, upstream, figures):
    sections = ['<p align="center">' + picture("assets/hero", "svg", "Solved Conjectures — Machine-Verified Mathematics") + '</p>',
                "This collection pairs each mathematical result with a paper, a Lean proof and independent numerical checks. "
                f"{PUBLIC_BYLINE} presents the results with discovery, formalization and audit by GPT-6.2 Astra and Gemini 4 Neon.",
                "## Paper Showcase"]
    cards, ledger, highlights = [], [], []
    for m in entries:
        slug = m["slug"]
        folder = f"solves/{slug}/"
        card = picture(f"assets/papers/{slug}-card", "png", "First page of " + m["title"])
        title, result, summary = (html.escape(m[k]) for k in ("title", "result_type", "plain_english_summary"))
        cards.append(f'<a href="{folder}paper.pdf">{card}</a><br><strong>{title}</strong><br>'
                     f'<a href="{m["arxiv_url"]}">arXiv:{m["arxiv_id"]}</a> · {result}<br>{summary}')
        axioms = ", ".join(f"`{x}`" for x in m["axioms"]) or "None"
        short = m["short_title"].replace("|", r"\|")
        ledger.append(f'| [{short}]({folder}README.md) · [{m["arxiv_id"]}]({m["arxiv_url"]}) '
                      f'| {m["result_type"]} | {axioms} | {row_artifacts(folder)} |')
        if slug in figures:
            fig = picture("assets/figures/" + slug, "svg", m["figure_caption"])
            highlights.append(f'<a href="{folder}README.md">{fig}</a><br>{html.escape(m["figure_caption"])}')
    sections.extend([two_columns(cards), "## Verification Ledger",
                     "| Problem and arXiv source | Result | Lean 4 axioms | Artifacts |\n|---|---|---|---|\n" + "\n".join(ledger)])
    if highlights:
        sections.extend(["## Visual Highlights", two_columns(highlights)])
    if upstream:
        rows = [f'| {u["title"]} · {u["context"]} | {u["result_type"]} | {u["scope"]} '
                f'| [{u["repository"]}#{u["number"]}]({u["url"]}) |' for u in upstream]
        sections.extend(["## Upstream Formalizations",
                         "| Work | Result | Scope | Pull request |\n|---|---|---|---|\n" + "\n".join(rows)])
    versions = ", ".join(sorted({m["lean_version"] for m in entries}))
    sections.extend(["## Four-Gate Verification Standard",
                     "1. **Statement audit.** Gemini 4 Neon compares the definitions, quantifiers and boundary cases with the cited source.\n"
                     f"2. **Kernel build.** Lean {versions} checks the proofs with their pinned Mathlib revision and zero warnings.\n"
                     "3. **Axiom check.** Each main theorem reports its dependencies with `#print axioms`. "
                     "Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.\n"
                     "4. **Independent calculation.** A standalone Python program checks published examples and concrete cases using exact arithmetic.",
                     "### Reproduce the proofs",
                     "From this repository, use a Lean project with the toolchain and Mathlib revision recorded in each entry.",
                     "```sh\nbash scripts/verify_all.sh /path/to/lean-project\n```",
                     "In the local Lean lab, `source ~/Downloads/lean-lab/env.sh` and run `bash scripts/verify_all.sh`. "
                     "To rebuild the catalog and paper cards, run `python3 scripts/build_repo.py` with Pillow and Poppler installed.",
                     "[Contributing](CONTRIBUTING.md) · [MIT license](LICENSE)"])
    return "\n\n".join(sections) + "\n"


def entry_readme(m, has_figure):
    slug = m["slug"]
    audit = ((ROOT / "solves" / slug / "verification.txt").read_text(encoding="utf-8")).splitlines()
    name = m["main_theorem_name"]
    report = next((line for line in audit if line.startswith(f"'{name}' depends on axioms:") or
                   line.startswith(f"'{name}' does not depend on any axioms")), None)
    if not report:
        raise ValueError(f"{slug}: no verbatim axiom output for {name}")
    authors = m["original_authors"]
    byline = " and ".join(authors) if len(authors) < 3 else ", ".join(authors[:-1]) + ", and " + authors[-1]
    ref = f'[{m["original_paper_title"]}]({m["arxiv_url"]})'
    sections = [f'# {m["title"]}', f'**{m["result_type"]}** · Verified {m["verified_date"]} · {PUBLIC_BYLINE}',
                m["plain_english_summary"], row_artifacts("") + " · [TeX](paper.tex)",
                f'Original question by {byline} in {ref} ({m.get("source_location", "open question")}).',
                "## Exact statement", m["statement_markdown"]]
    if m.get("lean_signature"):
        sections.extend([f'Lean declaration in `{name.rpartition(".")[0] or "_root_"}`',
                         "```lean\n" + m["lean_signature"] + "\n```"])
    if has_figure:
        sections.extend([picture("../../assets/figures/" + slug, "svg", m["figure_caption"]), m["figure_caption"]])
    sections.extend(["## Verification",
                     f'Gemini 4 Neon passed the statement-fidelity audit. Lean {m["lean_version"]} accepted the proof with zero warnings '
                     f'using Mathlib `{m["mathlib_revision"]}`.',
                     "```text\n"+report+"\n```", m["check_summary"],
                     "[Read the complete four-gate transcript](verification.txt).",
                     "## Reproduce", "From the repository root with a matching Lean project available, run",
                     f'```sh\nentry="$PWD/solves/{slug}"\n(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")\n'
                     'python3 "$entry/verify.py"\n```',
                     "Discovery, formalization and audit by GPT-6.2 Astra and Gemini 4 Neon. [Return to the catalog](../../README.md)."])
    return "\n\n".join(sections) + "\n"


class HtmlLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if not value:
                continue
            if key in ("src", "href"):
                self.links.append(value)
            elif key == "srcset":
                self.links.extend(item.strip().split()[0] for item in value.split(",") if item.strip())
            elif key == "id" or (tag == "a" and key == "name"):
                self.ids.add(value)


def markdown_links(content):
    # Fences and inline code contain commands and Lean syntax, not document links.
    content = re.sub(r"(?ms)^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?^ {0,3}\1[ \t]*$", "", content)
    content = re.sub(r"(`+)[^\n]*?\1", "", content)
    parser = HtmlLinks()
    parser.feed(content)
    parser.close()
    # Include inline Markdown links, images and the targets of reference definitions.
    dest = r'(?:<([^>\n]+)>|((?:\\.|[^\s()\\]|\((?:\\.|[^()\n])*\))+))'
    for pattern in (r'\]\(\s*' + dest, r'(?m)^ {0,3}\[[^\]]+\]:[ \t]*' + dest):
        for m in re.finditer(pattern, content):
            parser.links.append(re.sub(r'\\([()\\])', r'\1', m[1] or m[2]))
    for heading in re.findall(r"(?m)^#{1,6}\s+(.+?)\s*#*\s*$", content):
        name = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
        unique = name
        i = 0
        while unique in parser.ids:
            i += 1
            unique = f"{name}-{i}"
        parser.ids.add(unique)
    return parser.links, parser.ids


def check_links(stage):
    def visible(path):
        candidate = stage / path
        return candidate if candidate.exists() else ROOT / path
    pages = {p.relative_to(ROOT) for p in ROOT.rglob("*.md")
             if not any(s.startswith(".") for s in p.relative_to(ROOT).parts)}
    pages.update(p.relative_to(stage) for p in stage.rglob("*.md"))
    index = {p: markdown_links(visible(p).read_text(encoding="utf-8")) for p in pages}
    count = 0
    for page, (links, _) in index.items():
        for url in links:
            parsed = urlsplit(url)
            if parsed.scheme or parsed.netloc:
                continue
            raw = unquote(parsed.path)
            relative = Path(raw.lstrip("/")) if raw.startswith("/") else page.parent / raw if raw else page
            target = (ROOT / relative).resolve()
            try:
                key = target.relative_to(ROOT)
            except ValueError:
                raise ValueError(f"{page}: link leaves repository: {url}") from None
            if not visible(key).exists():
                raise ValueError(f"{page}: missing relative target: {url}")
            if parsed.fragment and key in index and unquote(parsed.fragment) not in index[key][1]:
                raise ValueError(f"{page}: missing heading or anchor: {url}")
            count += 1
    return count


def build():
    entries = read_entries()
    upstream = json.loads((ROOT / "upstream.json").read_text(encoding="utf-8"))
    for tool in ("pdftoppm", "pdftotext"):
        if not shutil.which(tool):
            raise ValueError(f"Install Poppler so {tool} is available on PATH")
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".build-") as tmp:
        stage = Path(tmp)
        figures = {m["slug"] for m in entries if figure_available(stage, m)}
        previews = render_cards(stage, entries)
        social_preview(stage, previews)
        for m in entries:
            readme = stage / "solves" / m["slug"] / "README.md"
            readme.parent.mkdir(parents=True)
            readme.write_text(entry_readme(m, m["slug"] in figures), encoding="utf-8")
        (stage / "README.md").write_text(root_readme(entries, upstream, figures), encoding="utf-8")
        count = check_links(stage)
        outputs = [stage / "README.md", *(stage / "solves").rglob("README.md"),
                   *(p for p in (stage / "assets").rglob("*") if p.is_file())]
        for file in outputs:
            target = ROOT / file.relative_to(stage)
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists() or file.read_bytes() != target.read_bytes():
                os.replace(file, target)
        expected = {f'{m["slug"]}-card-{t}.png' for m in entries for t in THEMES}
        for card in (ROOT / "assets/papers").glob("*-card-*.png"):
            if card.name not in expected and card.name.endswith(("-card-dark.png", "-card-light.png")):
                card.unlink()
    print(f"Built {len(entries)} entries, {2*len(entries)} paper cards and the social preview. "
          f"Checked {count} relative links and all proof sources.")


if __name__ == "__main__":
    try:
        build()
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as err:
        raise SystemExit(f"Catalog build failed: {err}") from None
