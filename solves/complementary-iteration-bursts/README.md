# Slow iteration for sparse complementary sequences

**Counterexample** · Verified 2026-12-02 · LuminaBench

A superquadratic excluded sequence takes five updates at infinitely many inputs where the proposed bound is two. An adjustable block length gives arbitrarily large delays.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Chai Wah Wu in [Algorithms for Complementary Sequences](https://arxiv.org/abs/2409.05844v10) (Conjecture 2, printed and physical page 18. Counting function and fixed-point map on page 2, prime control on page 3 and Algorithm 1 on page 4.).

## Exact statement

Wu’s Conjecture 2 fails already at k=1. For each fixed block width L≥2, the displayed superquadratic excluded sequence needs L+1 updates infinitely often.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

34,181 exact comparisons, including 1,360 prescribed traces, and a literal complement sieve across six block widths.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/complementary-iteration-bursts"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
