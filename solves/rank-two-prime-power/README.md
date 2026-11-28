# Lifted zero sums in rank two at prime powers

**Proof** · Verified 2026-11-28 · LuminaBench

For q a positive power of a prime at least five, 4q−3 admissible integer pairs force a subset whose sum is zero modulo q and nonzero modulo q². This threshold is sharp.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [On zero-sum problems of new types](https://arxiv.org/abs/2606.18234v5) (Conjecture 1.1(ii) and Definition 1.2; restricted here to n=p^e, p≥5 prime, e≥1.).

## Exact statement

For every prime $p\ge5$ and integer $e\ge1$, $w_2(p^e)=4p^e-3$. Li, Ling, Sun and Zhu (arXiv:2610.19965v1) proved the $e=1$ case as part of their $2^k3^\ell p$ theorem.

Lean declaration in `_root_`

```lean
∀ p e : ℕ, p.Prime → 5 ≤ p → 1 ≤ e →
    let n := p ^ e
    IsLeast {k : ℕ | 0 < k ∧ ∀ a : Fin k → Fin 2 → ℤ,
      (∀ i, ∃ j, ¬ (n : ℤ) ∣ a i j) →
      ∃ s : Finset (Fin k), (∀ j, (n : ℤ) ∣ ∑ i ∈ s, a i j) ∧
        (∃ j, ¬ (n : ℤ) ^ 2 ∣ ∑ i ∈ s, a i j)} (4 * n - 3)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Lean kernel checks the simultaneous induction, integer representatives and sharp lower bound. Independent subset-sum controls include q=5, 7, 25 and 49.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/rank-two-prime-power"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
