# Strict ratio monotonicity for sums of cubed trinomial coefficients

**Proof** · Verified 2026-11-27 · LuminaBench

For sums of cubed trinomial coefficients, consecutive ratios increase strictly to 27. The ratios of consecutive nth roots decrease strictly to 1.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [A new kind of numbers and related congruences](https://arxiv.org/abs/2607.07638v3) (Section 4, Conjecture 4.2).

## Exact statement

Let $a_n$ be the sum of the cubes of the three-part multinomial coefficients of total $n$. Then $a_{n+1}/a_n$ is strictly increasing for $n\ge0$ and tends to 27. The successive-root ratios $a_{n+1}^{1/(n+1)}/a_n^{1/n}$ are strictly decreasing for $n\ge1$ and tend to 1. The recurrence and asymptotic were recorded in [OEIS A141057](https://oeis.org/A141057). The proof derives the recurrence from the defining sum and establishes strictness over both complete index ranges.

Lean declaration in `_root_`

```lean
theorem result :
  let r := fun n : ℕ => (f 3 (n+1) : ℝ) / (f 3 n : ℝ)
  let b := fun n : ℕ => (f 3 n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  let s := fun n : ℕ => b (n+1) / b n
  StrictMono r ∧ Filter.Tendsto r Filter.atTop (nhds 27) ∧
    StrictAntiOn s (Set.Ici 1) ∧ Filter.Tendsto s Filter.atTop (nhds 1)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A separate integer calculation verifies the differential identity, certifies ten polynomial inequalities for every integer offset, and checks the recurrence, ratio envelopes, and initial comparisons directly from trinomial coefficients.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/trinomial-cube-ratios"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
