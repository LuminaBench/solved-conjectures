# Binomial characteristic coefficients and spectral inclusion for parallel-edge paths

**Proof** · Verified 2026-11-30 · LuminaBench

Both properties extend to every positive edge multiplicity. We give the explicit coefficient at every degree and prove spectral inclusion whenever the smaller length plus one divides the larger length plus one.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emily Gullerud, Rita Johnson, and aBa Mbirika in [Tridiagonal real symmetric matrices with a connection to Pascal's triangle and the Fibonacci sequence](https://arxiv.org/abs/2201.08490v3) (Question 5.2, parallel-edge path matrices, with the sign convention of Definition 2.6 and the inclusion in Theorem 4.5).

## Exact statement

For path adjacency matrices with the same positive integer edge multiplicity, do the binomial coefficient formula and the original spectral containment condition extend?

Lean declaration in `_root_`

```lean
∀ b : ℕ, 0 < b →
    (∀ d j : ℕ, ((-(mat b (d+2*j)).charmatrix).det).coeff d =
      (-1:ℝ)^(d+j)*(b:ℝ)^(2*j)*(Nat.choose (d+j) j : ℝ) ∧
      ((-(mat b (d+2*j+1)).charmatrix).det).coeff d = 0) ∧
    (∀ m n : ℕ, m+1 ∣ n+1 → spectrum ℝ (mat b m) ⊆ spectrum ℝ (mat b n))
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean defines the weighted adjacency matrices, checks the four-vertex double-edge example, expands two determinant cofactors to obtain the weighted recurrence, and proves the binomial coefficients and actual matrix spectrum inclusion. Independent integer checks cover 10,584 coefficient entries and 880 exact polynomial divisions.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/parallel-edge-path-matrices"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
