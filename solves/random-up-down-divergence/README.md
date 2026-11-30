# A divergent orbit in the supercritical random up-down map

**Proof** · Verified 2026-11-30 · LuminaBench

Yes. The probability that the orbit starting from x never repeats tends to one as x tends to infinity. A return at great height requires a long time interval with nonpositive multiplicative drift, which the strong law rules out at the required scale.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Oleg Vasilyev in [Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph](https://arxiv.org/abs/2611.20344v2) (Section 7, Question 7.8, with Definition 1.1 and Proposition 3.9(b)).

## Exact statement

If every positive integer independently selects the ceiling-up branch with probability p greater than log base three of two, does the resulting fixed map almost surely have an orbit tending to infinity?

Lean declaration in `_root_`

```lean
∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → Real.log 2 < (p : ℝ) * Real.log 3 →
    ∀ᵐ w : ℕ → Bool ∂Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p),
      ∃ x : ℕ, 0 < x ∧ Tendsto
        (fun n : ℕ => (fun y : ℕ => if w y then (3*y+1)/2 else (y+1)/2)^[n] x)
        atTop atTop
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the rounded-path inequalities, the strong-law argument, exact equality of finite survival probabilities in the time and site models, and divergence in the original random map. An independent exact checker enumerates paths and finite environments.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/random-up-down-divergence"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
