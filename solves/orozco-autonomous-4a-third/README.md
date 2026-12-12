# The fourth coefficients of the autonomous polynomials of order 4

**Proof** · Verified 2026-12-12 · LuminaBench

Orozco López studied polynomials built from complete Bell polynomials that arise from power-series solutions of the differential equation y'''' = e^(ay). From the first few cases he conjectured a formula for their fourth-highest coefficient: (5a/2)(n − 1)C(n,5). The formula holds for every n ≥ 5. The proof is elementary: one standard recurrence for Bell polynomials, an induction that tracks four coefficients at once, and three binomial identities. Two entries of the source's table are misprinted; neither affects the conjecture. We also prove the first correction for every order k ≥ 2. At degree n−k+1 the usual Stirling count must exclude the C(n,k) partitions with one k-element block and only singletons left over.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ronald Orozco López in [Solution of the Differential Equation y^(k) = e^(ay), Special Values of Bell Polynomials and (k,a)-Autonomous Coefficients](https://arxiv.org/abs/2103.13478v2) (Conjecture 4, eq. (74), physical page 23 of arXiv v2, with Theorems 2 and 4, Definitions 3, 5, 13, 14, the listed polynomials A_1..A_11 (p. 22) and Table 3 (p. 23). Version of record: J. Integer Sequences 24 (2021), Article 21.8.6, Conjecture 34.).

## Exact statement

Conjecture 4 is true. Let A_1 = A_2 = A_3 = x, A_4 = a and A_{n+4} = a·B_n(A_1, …, A_n) for n ≥ 1, with B_n the complete exponential Bell polynomial. Then the coefficient of x^{n−3} in A_{n+4}, the (4,a)-autonomous coefficient [[n, n−3]]_(4,a), equals a(10·C(n,5) + 15·C(n,6)) = (5a/2)(n − 1)·C(n,5) for every n ≥ 5, where 5(n − 1)C(n,5) is always even. This holds over any commutative ring. The Lean theorem also proves that such a sequence exists.

Lean declaration in `_root_`

```lean
∀ (R : Type) [CommRing R] (a : R), (∃ A, IsAutonomous A) ∧ ∀ A, IsAutonomous A → ∀ n ≥ 5, 2 * (A (n+4)).coeff (n−3) = 5 * a * (n − 1) * C(n,5) ∧ (A (n+4)).coeff (n−3) = a * ((5 * (n−1) * C(n,5) / 2 : ℕ) : R), where IsAutonomous A := A 1 = X ∧ A 2 = X ∧ A 3 = X ∧ A 4 = C a ∧ ∀ n ≥ 1, A (n+4) = C a * Bell n A and Bell n y = ∑ p : Nat.Partition n, p.parts.bell * (p.parts.map y).prod
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every commutative ring, every a and every n ≥ 5, both as 2·coefficient = 5a(n − 1)C(n,5) and with the exact natural quotient 5(n − 1)C(n,5)/2. The independent checker builds Bell polynomials from the explicit partition formula in exact arithmetic over Z[a][x]. It confirms the formula for n ≤ 20, the Bell recurrence and its order-4 form, the induction claims, the counting meaning of the numbers e(m,t) by enumerating set partitions, the binomial identities, rows 0–7 of the source's Table 3 with its two misprints corrected, and the listed polynomials A_5 to A_11.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/orozco-autonomous-4a-third"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
