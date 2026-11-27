# Counting zeros in a Lucas period at a least common multiple

**Proof** · Verified 2026-11-27 · LuminaBench

Count the zeros in a shortest period of the recurrence. At the least common multiple of two eligible moduli, the count is the larger of their two counts.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Brennan Benfield and Oliver Lippard in [Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers](https://arxiv.org/abs/2407.20048v2) (Conjecture 5.2, Table 8, with the hypotheses of Theorem 4.27).

## Exact statement

Let $U_0=0$, $U_1=1$, and $U_{j+2}=aU_{j+1}-U_j$. Write $w(m)$ for the number of zeros in one shortest period modulo $m$. For $m,n>1$, assume $a$ is odd or both moduli are odd, as in the referenced Theorem 4.27. Then $w(\operatorname{lcm}(m,n))=\max(w(m),w(n))$. The two possible orders give all four entries of Table 8.

Lean declaration in `_root_`

```lean
theorem result :
  ∀ (a : ℤ) (m n : ℕ), 1 < m → 1 < n → (Odd a ∨ (Odd m ∧ Odd n)) →
    f a (Nat.lcm m n) = max (f a m) (f a n)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker computes shortest scalar periods directly, verifies return matrices by binary powering, compares every table cell, and checks 29,524 admissible triples.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/pisano-zero-table"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
