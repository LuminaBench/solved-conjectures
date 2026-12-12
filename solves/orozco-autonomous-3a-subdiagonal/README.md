# The third coefficients of the autonomous polynomials of order 3: Orozco López's Conjecture 3 holds after an index correction

**Proof** · Verified 2026-12-12 · LuminaBench

Orozco López studied polynomials built from complete Bell polynomials that come from power-series solutions of y''' = e^(ay). He conjectured that their third-highest coefficient is a·C(C(n,2),2), and listed its values 0, 0, 3, 15, 45, 105, … for a = 1. The formula and the list disagree by one step in n: the list, and the paper's own table, match a·C(C(n−1,2),2) = 3a·C(n,4). We prove this corrected formula for every n ≥ 2, and show that the printed formula is too large by exactly 3a·C(n,3). The proof tracks the three leading coefficients through the recurrence for Bell polynomials; combinatorially, the coefficient counts the ways to choose two disjoint pairs from n points.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ronald Orozco López in [Solution of the Differential Equation y^(k) = e^(ay), Special Values of Bell Polynomials and (k,a)-Autonomous Coefficients](https://arxiv.org/abs/2103.13478v2) (Conjecture 3, eq. (66) and list (67), physical page 21 of arXiv v2, with Theorems 2 and 4, Definitions 3, 5, 13, 14, the listed polynomials A_3..A_10 and Table 2 (p. 20). Version of record: J. Integer Sequences 24 (2021), Article 21.8.6, Conjecture 29 (p. 24). arXiv v1: Conjecture 3, eqs. (88)-(89).).

## Exact statement

Conjecture 3 is true after correcting an index misprint, and false as printed. Let A_1 = A_2 = x, A_3 = a and A_{n+3} = a·B_n(A_1, …, A_n) for n ≥ 1, with B_n the complete exponential Bell polynomial, over any commutative ring. Then for every n ≥ 2 the coefficient of x^{n−2} in A_{n+3}, the (3,a)-autonomous coefficient [[n, n−2]]_(3,a), equals a·C(C(n−1,2),2) = 3a·C(n,4). The formula printed in the source, a·C(C(n,2),2), exceeds it by exactly 3a·C(n,3). The source's own list (67), (0, 0, 3, 15, 45, 105, …) from n = 2, and its Table 2 fix the corrected reading.

Lean declaration in `_root_`

```lean
∀ (R : Type) [CommRing R] (a : R), (∃ A, IsAutonomous A) ∧ ∀ A, IsAutonomous A → ∀ n ≥ 2, (A (n+3)).coeff (n−2) = a * (C(C(n−1,2),2) : ℕ) ∧ (A (n+3)).coeff (n−2) = 3 * a * C(n,4) ∧ a * (C(C(n,2),2) : ℕ) − (A (n+3)).coeff (n−2) = 3 * a * C(n,3), where IsAutonomous A := A 1 = X ∧ A 2 = X ∧ A 3 = C a ∧ ∀ n ≥ 1, A (n+3) = C a * Bell n A and Bell n y = ∑ p : Nat.Partition n, p.parts.bell * (p.parts.map y).prod
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every commutative ring, every a and every n ≥ 2: the corrected formula, its closed form 3a·C(n,4), and the discrepancy 3a·C(n,3) of the printed formula, together with the existence of the sequence. The independent checker builds Bell polynomials from the explicit partition formula in exact arithmetic over Z[a][x]. It confirms all three parts for 2 ≤ n ≤ 22 and every step of the proof, and counts e(m,t) by enumerating set partitions. It also reproduces Table 2 (rows 0–7), the listed polynomials A_3…A_10 and the list (67), which equals A050534(n − 1).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/orozco-autonomous-3a-subdiagonal"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
