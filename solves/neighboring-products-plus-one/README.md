# A power of two plus one from adjacent products of a permutation

**Proof** · Verified 2026-11-27 · LuminaBench

For every n greater than one, the integers from 1 to n can be ordered so that the sum of adjacent products is one more than a power of two.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [On permutations of {1,…,n} and related topics](https://arxiv.org/abs/1811.10503v6) (Conjecture 4.8(i), equation (4.6), and Remark 4.8).

## Exact statement

For every $n>1$ there exist a permutation $\pi$ of $\{1,\ldots,n\}$ and an integer $m\geq0$ with $\sum_{k=1}^{n-1}\pi(k)\pi(k+1)=2^m+1$.

Lean declaration in `_root_`

```lean
theorem result : ∀ n : ℕ, 1 < n → ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ ∃ m : ℕ, f l = 2^m+1
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies two finite seed intervals and a constructive induction for every order. An independent program enumerates the seed permutations and rebuilds paths for 251 selected orders through 4097.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/neighboring-products-plus-one"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
