# Distance balance can fail at a shifted threshold

**Counterexample** · Verified 2026-12-02 · LuminaBench

Every pair in a 24-vertex graph has equally many vertices closer to either endpoint. At threshold two, one pair has counts 17 and 18. Replacing vertices by independent copies yields such graphs of every order divisible by 24.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Linus Tang in [Extremal bounds on peripherality measures](https://arxiv.org/abs/2306.15702v1) (Conjecture 6.8 in arXiv v1, physical page 12. Journal numbering is Conjecture 6.3, Discrete Mathematics Letters 12 (2023), p. 207.).

## Exact statement

Every pair in a 24-vertex graph has equally many vertices closer to either endpoint. At threshold two, one pair has counts 17 and 18. Replacing vertices by independent copies yields such graphs of every order divisible by 24.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All ordered vertex pairs in two connected graphs of 24 and 76 vertices, using independent breadth-first distance computations.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/nt-distance-balance"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
