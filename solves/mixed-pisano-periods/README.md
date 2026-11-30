# A two-period criterion for mixed zero counts in a generalized Fibonacci sequence

**Proof** · Verified 2026-11-30 · LuminaBench

Compute the two input periods. The combined period has a single zero precisely when the largest power of two dividing the first period is at least as large as the largest power of two dividing the second. The criterion works for overlapping moduli.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Brennan Benfield and Oliver Lippard in [Connecting Zeros in Pisano Periods to Prime Factors of $K$-Fibonacci Numbers](https://arxiv.org/abs/2407.20048v2) (Question 4.32, Section 4.2, and the K-Fibonacci sequence and period-product identities in Section 4).

## Exact statement

For even K, if the K-Fibonacci periods at m and n contain respectively one zero and either two or four zeros, when does the period at lcm(m,n) contain just one?

Lean declaration in `_root_`

```lean
∀ (K : ℤ) (m n : ℕ), Even K → 1 < m → 1 < n → (Even m ∨ Even n) →
    let step (d : ℕ) := fun u : ZMod d × ZMod d => (u.2,(K : ZMod d)*u.2+u.1)
    let period (d : ℕ) := Function.minimalPeriod (step d) (0,1)
    let zeros (d : ℕ) := ((Finset.range (period d)).filter
      (fun i => (((step d)^[i]) (0,1)).1 = 0)).card
    zeros m = 1 → (zeros n = 2 ∨ zeros n = 4) →
      (zeros (Nat.lcm m n) = 1 ↔ Odd (period n / Nat.gcd (period m) (period n)))
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean derives the first-zero spacing, least periods, and the lcm and valuation identities from the recurrence. The independent checker explicitly follows the modular pair orbit for each eligible ordered pair at five even coefficients.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/mixed-pisano-periods"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
