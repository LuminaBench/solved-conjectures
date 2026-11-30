# A primitive seed obstructs a uniform Pisano–Legendre quadratic coefficient

**Disproved** · Verified 2026-11-30 · LuminaBench

For the coprime seeds (1,21), the odd prime 419 produces a full period of 209 nonzero squares and imbalance 209. The minimum prime with this imbalance is at most 419, less than one hundredth of 209 squared.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by J. D. Andoyo in [(a,b)-Fibonacci-Legendre Cordial Graphs and k-Pisano-Legendre Primes](https://arxiv.org/abs/2601.10561v1) (Question 5.1, read with the unique quadratic-coefficient conjecture (4.1) and Definitions 2.6–2.7; the numerical question misnumbers its reference as 4.2).

## Exact statement

Can the quadratic coefficient in the minimum Pisano–Legendre prime bound always be chosen between 0.01 and 0.1?

Lean declaration in `_root_`

```lean
¬ ∀ a b : ℤ, (a,b) ≠ (0,0) → ∃ c : ℝ, 1/100 ≤ c ∧ c ≤ 1/10 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    let s := fun i : ℕ => (fun v : ZMod p × ZMod p => (v.2,v.1+v.2))^[i] ((a:ZMod p),(b:ZMod p))
    ∀ T : ℕ, 0 < T → s T = s 0 → (∀ t, 0 < t → t < T → s t ≠ s 0) →
      c * (2 * (({i : Fin T | (s i.val).1 ≠ 0 ∧ ∃ x : ZMod p, x^2 = (s i.val).1} : Set (Fin T)).ncard : ℝ) - T)^2 < p
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean computes the multiplicative order from the prime divisors of 209, identifies the entire periodic Fibonacci orbit, proves every term is a nonzero square, and contradicts the quantitative lower bound. The independent checker directly traverses all 209 states.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/pisano-legendre-constant"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
