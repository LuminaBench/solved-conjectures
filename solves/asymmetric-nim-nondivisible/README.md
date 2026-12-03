# The least period in the nondivisible case of four-exclusion Nim

**Proof** · Verified 2026-12-03 · LuminaBench

When four removals are forbidden, the pattern of heap values repeats with a fixed increase. This paper proves the exact shortest repeat length for every pair in the remaining case of the 2019 conjecture. Together with paper 80, it covers all three cases.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Urban Larsson, Indrajit Saha, and Koki Suetsugu (Appendix A) in [A brief conversation about subtraction games](https://arxiv.org/abs/2405.20054v2) (Conjecture A.7, third line in the period display. Originally Conjecture 1 of Suetsugu and Abuku (2019), pp. 38–39.).

## Exact statement

For exclusions {a,b,a+b,a+2b}, assume b≥2a and a does not divide b. Let E be the distance from b to a nearest multiple of 2a. The least eventual arithmetic period is (b²−aE)/gcd(a,b), and the shift holds from heap zero.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean derives the least period from raw legal moves and mex. A separate checker verifies the original source numerator, all shifts, and least cyclic first-difference periods for 612 parameter pairs and 2,874,280 raw heaps, with 55,050 direct option-set controls and two rejected mutations.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/asymmetric-nim-nondivisible"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
