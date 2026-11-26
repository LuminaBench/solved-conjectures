# Contributing

Each folder in `solves/` contains one result with a precise scope and a source citation.

1. Record the original authors, versioned arXiv link, question, hypotheses and exact conclusion.
2. Gate 1 — Have Gemini 4 Neon audit the Lean definitions and quantifiers against the original.
3. Gate 2 — Build the standalone Lean proof with the pinned Lean and Mathlib versions and zero warnings.
4. Gate 3 — Record `#print axioms` for the main theorem and check every reported dependency against the standard axioms.
5. Gate 4 — Run an independent exact Python check against published examples and representative cases.
6. Save the four gate outputs in `verification.txt`, including the proof and checker SHA-256 hashes.
7. Add `solves/<slug>/` with `Proof.lean`, `paper.tex`, `paper.pdf`, `verify.py`, `verification.txt` and `meta.json`.
8. Follow an existing `meta.json` for the schema. Put the exact statement and checker summary in the metadata.
9. For a new illustration, include `figure-dark.svg` and `figure-light.svg` in the new solve folder with a caption.
10. With Python 3.9+, Pillow and Poppler’s `pdftoppm` and `pdftotext` available, run `python3 scripts/build_repo.py`.
11. Run `bash scripts/verify_all.sh /path/to/lean-project`, inspect both themes, then commit. Upstream-only work goes in `upstream.json`.
