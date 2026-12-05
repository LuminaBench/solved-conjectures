# An off-orbit integer at infinite depth in optimal jumping sequences

**Disproof** · Verified 2026-12-05 · LuminaBench

To jump from a larger integer to a smaller one, pay their ratio. Some integer occurs arbitrarily deep in minimum-cost jump patterns even though it never appears in the sequence obtained by repeatedly multiplying by e and rounding. A strictly cheaper 552-jump route between two rounded-orbit terms forces the discrepancy.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Steve Butler, Ron Graham, and Nan Zang in [Jumping Sequences](https://arxiv.org/abs/0807.2890v1) (Conjecture 8, Journal of Integer Sequences 11 (2008), Article 08.4.5, p. 10. The corresponding conjecture in arXiv:0807.2890v1 is unnumbered.).

## Exact statement

There is a positive integer in every iterate image of the least optimal predecessor for ratio costs that is absent from the rounded exponential orbit starting at one.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent exact-rational program reconstructs 925 roundings of e, checks the 552-edge alternative and determines the sign of a single rational cost difference with a 1,022,056-bit numerator.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/optimal-jumping-sequences"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
