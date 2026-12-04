# Hankel determinants of the diagonal sums of inverse Pascal-like matrices

**Proof** · Verified 2026-12-04 · LuminaBench

Barry predicted an exact formula for determinants made from diagonal sums of an inverse Pascal-like matrix. A change of basis reduces each determinant to one with three nonzero diagonals and proves his formula at every size.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Paul Barry in [On the Inverses of a Family of Pascal-Like Matrices Defined by Riordan Arrays](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry3/barry252.pdf) (Section 4, unnumbered conjecture immediately following Proposition 18, p. 16. Also stated on p. 3.).

## Exact statement

For the diagonal sums mₙ of T(r)⁻¹, the Hankel determinant det(mᵢ₊ⱼ)₀≤ᵢ,ⱼ≤ₙ is r^choose(n,2)(r+1)^ceil(n²/2) times the nth coefficient of (1+x−(r+2)x²−rx³)/(1−2(r+2)x²+r²x⁴).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent exact checker builds the original Pascal-like matrix, inverts it by forward substitution, and computes each Hankel determinant by fraction-free elimination. It also checks every entry of the transformed finite matrices.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/inverse-pascal-hankel"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
