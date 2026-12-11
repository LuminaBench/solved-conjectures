# Cyclic Young graphs of odd order and a sharp parameter threshold

**Proof** · Verified 2026-12-11 · LuminaBench

Multiplying a number by a fixed integer can reverse its base-g digits. A Young graph records the pairs of carries that can occur. Kendrick predicted a family in which the ordinary carry pairs form a cycle of length 2n−1 after two special vertices are set aside. We give every carry pair and edge label explicitly. The hypothesis t ≥ 3 is sharp. At t = 2 an extra arrow goes to a diagonal pair, giving one vertex two surviving successors for every n ≥ 2.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et al.](https://arxiv.org/abs/1410.0106v3) (Kendrick, Young Graphs: 1089 et al., Conjecture 1 and Definition 7 on p.16 throughout v1, v2 and v3. Retained as Conjecture 35, Definition 34, JIS 18 (2015), Article 15.9.7, p.20.).

## Exact statement

Let g = (n²+n)t − n² + n + 1 and k = n²t − (n−1)². For all n ≥ 2 and t ≥ 3, we have 2 ≤ k < g and Y(g,k) belongs to Z_{2n−1} under Kendrick’s Definition 7. The 2n−1 nodes count the directed cycle, excluding the start and [0,0]. For all n ≥ 2 at t = 2, Y(g,k) is not cyclic of any order.

Lean declaration in `_root_`

```lean
(∀ t n : ℕ, 3 ≤ t → 2 ≤ n → (2 ≤ n ^ 2 * t - (n - 1) ^ 2 ∧ n ^ 2 * t - (n - 1) ^ 2 < (n ^ 2 + n) * t - n ^ 2 + n + 1) ∧ Cyclic ((n ^ 2 + n) * t - n ^ 2 + n + 1) (n ^ 2 * t - (n - 1) ^ 2) (2 * n - 1)) ∧ (∀ n m : ℕ, 2 ≤ n → ¬ Cyclic ((n ^ 2 + n) * 2 - n ^ 2 + n + 1) (n ^ 2 * 2 - (n - 1) ^ 2) m)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies both universal assertions. The independent checker enumerates all digit pairs for 149 parameter pairs with g ≤ 400. It reconstructs all labelled edges, pivots and graph conditions and checks the lattice calculation over 1,482 pairs with 2 ≤ n ≤ 40 and 3 ≤ t ≤ 40. At t = 2 it verifies the two surviving outgoing edges for 2 ≤ n ≤ 100, with a second brute-force check up to n = 12.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-young-graph-cyclic-family"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
