# An infinite range of Lucas zero counts that omits two

**Disproof** · Verified 2026-11-27 · LuminaBench

One recurrence has arbitrarily many zeros in its repeating period but never exactly two. Infinitely many positive parameter pairs have at most one zero for every modulus.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Brennan Benfield and Oliver Lippard in [Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers](https://arxiv.org/abs/2407.20048v2) (Conjecture 5.4, with case (vi) of Conjecture 5.3).

## Exact statement

For the recurrence $U_0=0$, $U_1=1$, $U_{k+2}=aU_{k+1}+bU_k$, count the zeros in its shortest eventual period modulo $m$. Conjecture 5.4 predicts that each positive count occurs at infinitely many moduli for every parameter pair in case (vi). The pair $(0,-2)$ has unbounded counts and omits two. Every pair $(t^2-t,t^3)$ with $t\ge2$ gives at most one zero at every modulus.

Lean declaration in `_root_`

```lean
theorem result :
  ¬ (∀ a b : ℤ, b ≠ 1 → b ≠ -1 → |a| - |b| ≠ 1 →
    ∀ n : ℕ, 0 < n → Set.Infinite {m : ℕ | 0 < m ∧ f a b m = n})
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

First-repeat cycle detection checks 5,500 positive-parameter cases. An independent odd-part order calculation matches 1,200 moduli. All 81 explicit large-count constructions pass.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/missing-pisano-orders"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
