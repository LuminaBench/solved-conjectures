# The length distribution of Drake’s permutation-indexed Dyck paths

**Proof** · Verified 2026-12-05 · LuminaBench

Drake turns every permutation avoiding the pattern 231 into a path. We count exactly how many paths of each length appear at every permutation size and prove his formula for all sizes combined.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Dan Drake in [Bijections from Weighted Dyck Paths to Schröder Paths](https://arxiv.org/abs/1006.1959v2) (Conjecture 15, equations (15) and (16), Journal of Integer Sequences 13 (2010), Article 10.9.2, p. 19. Conjecture 14 in arXiv:1006.1959v2.).

## Exact statement

For each positive permutation size, the path lengths have the shifted Narayana distribution specified by Drake. Summing over all sizes gives the square-root generating function of his second equation.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent program tests every permutation through size nine, reconstructs all 6,917 qualifying nonempty paths, and compares 65 generating series coefficients with independent binomial sums.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/drake-path-lengths"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
