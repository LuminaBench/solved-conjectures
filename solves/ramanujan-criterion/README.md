# A rational series satisfying Sun’s prime-square criterion

**Disproved** · Verified 2026-11-30 · LuminaBench

An explicit integer sequence yields a series of value −16 and all the required prime-square residues. Irrationality of π rules out the proposed analytic conclusion.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [New series for powers of π and related congruences](https://arxiv.org/abs/1911.05456v10) (Published Conjecture 1.1, equations (1.98) and (1.99), Electronic Research Archive 28 (2020), 1273–1342).

## Exact statement

Do the prescribed prime-square congruences characterize convergent rational Ramanujan-type series under the journal's binomial-family exclusion?

Lean declaration in `_root_`

```lean
¬ ∀ (a : ℕ → ℤ) (b c m : ℤ) (r : ℕ) (d : ℕ → ℕ),
    let w := fun k : ℕ => (((b : ℚ) * k + c) * (a k : ℚ)) / (m : ℚ)^k
    b*c*m ≠ 0 →
    Summable (fun k => (w k : ℝ)) →
    (¬ ∃ A x : ℤ, ∀ n : ℕ, a n = A * (Nat.choose (2*n) n : ℤ) *
      ∑ k ∈ Finset.range (n+1), (Nat.choose (2*k) k : ℤ)^2 *
        (Nat.choose (2*(n-k)) (n-k) : ℤ) * x^(n-k)) →
    1 ≤ r → r ≤ 3 → (∀ i < r, 0 < d i) →
    (∀ i < r, ∀ j < r, i ≠ j → Irrational (Real.sqrt ((d i : ℝ) / d j))) →
    ((∃ l : ℕ → ℚ, (∀ i < r, l i ≠ 0) ∧
      ∑' k, (w k : ℝ) = (∑ i ∈ Finset.range r, (l i : ℝ) * Real.sqrt (d i)) / Real.pi) ↔
     ∃ (D : ℕ → ℕ) (C : ℕ → ℚ) (e : ℕ → ℤ),
       (∀ i < r, D i = d i) ∧ (∀ i < 3, 0 < D i) ∧
       (∀ i < r, C i ≠ 0) ∧
       (∀ i < r, (e i = 1 ∨ e i = -1) ∧ (¬ IsSquare (d i) → e i = -1)) ∧
       (r = 1 → e 0 = 1 → C 1 = 0 ∧ C 2 = 0) ∧
       ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ m * ∏ i ∈ Finset.range r, (d i : ℤ) →
         (∀ i < 3, ¬ p ∣ (C i).den) →
         ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
           ((∑ k ∈ Finset.range p, w k) - p *
             ∑ i ∈ Finset.range 3, C i * (jacobiSym ((if i < r then e i else 1) * (D i : ℤ)) p : ℚ)) *
               (v : ℚ) = (p : ℚ)^2 * u)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies every eligible prime and the full logical negation. The independent checker compares 200 actual partial sums with their closed form, tests eligible primes below 1,000, and rejects a unit mutation.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ramanujan-criterion"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
