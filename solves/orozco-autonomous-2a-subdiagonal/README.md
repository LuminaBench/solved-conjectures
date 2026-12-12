# The second coefficients of the autonomous polynomials of order 2

**Proof** · Verified 2026-12-12 · LuminaBench

Orozco López studied polynomials built from complete Bell polynomials that arise from power-series solutions of the differential equation y'' = e^(ay). From the first few cases he conjectured a formula for their second-highest coefficient: a^2 times (2^n − n − 1). The formula holds for every n. The proof is short and elementary: one standard recurrence for Bell polynomials and an induction.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ronald Orozco López in [Solution of the Differential Equation y^(k) = e^(ay), Special Values of Bell Polynomials and (k,a)-Autonomous Coefficients](https://arxiv.org/abs/2103.13478v2) (Conjecture 2, eq. (62), physical page 19 of arXiv v2, with Theorems 2 and 4, Definitions 3, 5, 13, 14 and Table 1. Version of record: J. Integer Sequences 24 (2021), Article 21.8.6, Conjecture 26.).

## Exact statement

Conjecture 2 is true. Let A_1 = x, A_2 = a and A_{n+2} = a·B_n(A_1, …, A_n) for n ≥ 1, with B_n the complete exponential Bell polynomial. Then the coefficient of x^{n−2} in A_{n+2}, the (2,a)-autonomous coefficient [[n, n−2]]_(2,a), equals a²(2ⁿ − n − 1) for every n ≥ 2. This holds over any commutative ring. The Lean theorem also proves that such a sequence exists.

Lean declaration in `_root_`

```lean
∀ (R : Type) [CommRing R] (a : R), (∃ A, IsAutonomous A) ∧ ∀ A, IsAutonomous A → ∀ n ≥ 2, (A (n+2)).coeff (n−2) = a^2 * (2^n − n − 1), where IsAutonomous A := A 1 = X ∧ A 2 = C a ∧ ∀ n ≥ 1, A (n+2) = C a * Bell n A and Bell n y = ∑ p : Nat.Partition n, p.parts.bell * (p.parts.map y).prod
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every commutative ring, every a and every n ≥ 2. The independent checker builds Bell polynomials from the explicit partition formula in exact arithmetic over Z[a][x]. It confirms the formula for n ≤ 22, the Bell recurrence, the three induction claims, rows 0–6 of the source's Table 1 and q_8. As a control, it shows that the k = 3 sibling conjecture fails as printed.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/orozco-autonomous-2a-subdiagonal"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
