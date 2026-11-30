# Prime reflection permits an arbitrary real series value

**Disproved** · Verified 2026-11-30 · LuminaBench

An integer binomial basis enforces reflection at every prime while allowing any prescribed real series value. The example sums to 1/π with base 16 and reflection parameter 1, contradicting the proposed divisibility.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [New series for powers of π and related congruences](https://arxiv.org/abs/1911.05456v10) (Published Conjecture 1.4 (Duality Principle), equations (1.101) and (1.102)).

## Exact statement

Must the denominator base divide the reflection parameter when an integer sequence satisfies the prime reflection and has a nonzero Ramanujan-type sum?

Lean declaration in `_root_`

```lean
¬ ∀ (a : ℕ → ℤ) (d D m : ℤ), d ≠ 0 → D ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬(p:ℤ) ∣ 6*d*D → ∀ k < p,
      (p:ℤ) ∣ a k - jacobiSym d p * D^k * a (p-1-k)) →
    (∃ k, a k ≠ 0) → m ≠ 0 →
    (∃ b d₁ d₂ d₃ : ℕ, 0 < b ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧
      ∃ (c : ℤ) (l₁ l₂ l₃ : ℚ), Filter.Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.range (n+1), (((b:ℝ)*k+c)*(a k:ℝ))/(m:ℝ)^k)
        Filter.atTop (nhds (((l₁:ℝ)*Real.sqrt d₁ + (l₂:ℝ)*Real.sqrt d₂ +
          (l₃:ℝ)*Real.sqrt d₃)/Real.pi))) →
    m ∣ D ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬(p:ℤ) ∣ d*D →
      ∃ u v : ℤ, ¬(p:ℤ) ∣ v ∧
        ((∑ k ∈ Finset.range p, (a k:ℚ)/(m:ℚ)^k) -
        (jacobiSym d p:ℚ)*∑ k ∈ Finset.range p, (a k:ℚ)/((D:ℚ)/m)^k)*(v:ℚ) = (p:ℚ)^2*u
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the binomial recurrence, every prime reflection, exact greedy approximation and convergence. An independent rational checker verifies the first 75 coefficients and all eligible reflected pairs up to prime 73.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/reflected-series-duality"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
