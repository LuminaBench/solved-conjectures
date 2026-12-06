# Long minimal abelian borders in binary words with one hole

**Proof** · Verified 2026-12-06 · LuminaBench

A binary word with one missing letter can have a prefix and suffix which can be filled and rearranged to match. This proof counts all words whose shortest such match omits only one or two positions. The answer is a count of isolated up steps in dispersed Dyck paths.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Francine Blanchet-Sadri, Kun Chen, and Kenneth Hawes in [Dyck Words, Lattice Paths, and Abelian Borders](https://arxiv.org/abs/1708.06461v1) (Conjecture 1, Section 6 of the AFL 2017 paper, printed p. 69. The expanded 2022 International Journal of Foundations of Computer Science edition retains all four clauses.).

## Exact statement

All four formulas of Blanchet-Sadri, Chen and Hawes’s Conjecture 1 hold for one-hole binary words and the isolated-ascent count A191386.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent program enumerates 2,818,044 one-hole words over lengths 3–15 and 18, computes their minimal borders from the possible one-counts, enumerates marked dispersed Dyck walks, and checks the separate walk recurrences.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/blanchet-sadri-chen-hawes-abelian-borders"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
