# Two exact periods for asymmetric four-exclusion Nim

**Proof** · Verified 2026-12-03 · LuminaBench

When the fourth forbidden move is a+2b, two ranges of the 2019 conjecture have exact formulas from heap zero. For a<b<2a the least period is 2a+b. If b is an integer multiple d of a and d is at least two, the least period is 4a times the ceiling of d/2.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Urban Larsson, Indrajit Saha, and Koki Suetsugu (Appendix A) in [A brief conversation about subtraction games](https://arxiv.org/abs/2405.20054v2) (Conjecture A.7, first and second cases in the period display, originally Conjecture 1 of Suetsugu and Abuku (2019). The first case is the locked headline.).

## Exact statement

For exclusions {a,b,a+b,a+2b}, if a<b<2a, the least arithmetic period is 2a+b with saltus a. If b=ad and d≥2, put h=⌈d/2⌉. The least period is 4ah and the saltus is ah. Both identities hold from heap zero.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Raw legal moves and mex determine both formulas in Lean. A separate checker verifies 2,322 parameter pairs, 4,961,136 heap values, 230,139 literal option-set controls, minimal cyclic first-difference periods and two mutations.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/asymmetric-nim-periods"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
