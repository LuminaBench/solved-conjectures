# A prime-three counterexample to Sun’s Conjecture 4.6

**Counterexample** · Verified 2026-11-27 · LuminaBench

At the allowed prime 3 and positive integer 1, the final weighted sum gives a reduced fraction whose denominator is divisible by 3.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [A family of polynomials and related congruences and series](https://arxiv.org/abs/2505.02767v4) (§4, Conjecture 4.6(ii), last assertion).

## Exact statement

Sun’s Conjecture 4.6(ii) asserts that a normalized difference of weighted binomial sums is a $p$-adic integer for every odd prime $p\ne5$ and every positive integer $n$. At $p=3$, $n=1$, the expression reduces to $43696784/1875$. The numerator is $2$ modulo $3$ and the denominator is $3\cdot 5^4$, so the expression has $3$-adic valuation $-1$. This refutes the conjunction as printed. The example concerns its final assertion.

Lean declaration in `_root_`

```lean
theorem result :
  ¬ (∀ p : ℕ, p.Prime → Odd p →
    let w := fun (N : ℕ) (c x a b : ℚ) =>
      ∑ k ∈ Finset.range N, (a * k + b) * c ^ k * f k x
    let congr := fun (u v : ℚ) => ((p : ℤ) ^ 2) ∣ (u - v).num
    let value := fun (u : ℚ) =>
      (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
        congr u ((jacobiSym (p : ℤ) 3 : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p))) ∧
      (p % 8 = 5 ∨ p % 8 = 7 → congr u 0)
    let integral := fun (z : ℚ) => ¬ p ∣ z.den
    congr (w p 16 (3/8) 0 1) (w p 81 (8/9) 0 1) ∧
    value (w p 81 (8/9) 0 1) ∧
    (p ≠ 5 → value (w p 1 (12/5) 0 1)) ∧
    ((p % 8 = 1 ∨ p % 8 = 3) → congr (w p 81 (8/9) 480 377) (122 * p)) ∧
    (3 < p → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 16 (3/8) 32 23 - p * w n 16 (3/8) 32 23) /
        ((p : ℚ) * n) ^ 2)) ∧
    (p ≠ 5 → ∀ n : ℕ, 0 < n →
      integral ((w (p*n) 1 (12/5) 104 69 - p * w n 1 (12/5) 104 69) /
        ((p : ℚ) * n) ^ 2)))
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Python independently applies Vandermonde’s identity to evaluate the polynomial as a sum of squares. The normalized difference reduces to 43696784/1875.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/sun-prime-three-counterexample"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
