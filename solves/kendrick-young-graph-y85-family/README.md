# The Young graphs Y(n^2-1, n^2-n-1) are all isomorphic to Y(8,5)

**Proof** · Verified 2026-12-11 · LuminaBench

A (g,k) reverse multiple is a number whose base-g digits, reversed, give k times the number (1089 x 9 = 9801 in base 10). Young and Sloane encode all of them in a directed graph whose nodes are pairs of carries, and Kendrick's Young graph Y(g,k) keeps the part of it that leads to special 'pivot' nodes. Kendrick conjectured in 2014 that for every n >= 3 the Young graph for base n^2-1 and multiplier n^2-n-1 has the same shape as Y(8,5). This is true. Combining the two carry equations shows that the first carry of each next node is n times the previous second carry, reduced modulo g, and only two digit values remain possible. Working through nine nodes gives the whole graph explicitly: 9 nodes and 17 edges, with node values that are polynomials in n. The graph is the same for every n, and at n = 3 it is Y(8,5). The result also holds under a stricter reading of Kendrick's definition, where the graph has 8 nodes.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et al.](https://arxiv.org/abs/1410.0106v3) (Conjecture 3 (Section 6.1), physical page 21 of arXiv v3, with the definitions of Section 2 (pages 3-5) and Definition 4 (pages 7-8). Version of record: J. Integer Sequences 18 (2015), Article 15.9.7, Conjecture 39; arXiv v1 and v2 number it Conjecture 4.).

## Exact statement

For 2 ≤ k < g, a node [p,q] has an edge to [s,t] iff some label (A,a) with 0 ≤ A,a ≤ g−1 and 0 ≤ s,t ≤ k−1 satisfies k a + q = A + t g and k A + s = a + p g; the starting node [[0,0]] acts as p = q = 0 with A, a ≠ 0 and has no incoming edges. H(g,k) is the set of nodes reachable from [[0,0]]. Even pivots are the nodes [x,x], odd pivots the nodes [r,s] with an edge to [s,r]. Y(g,k) keeps the nodes of H(g,k) that are pivots or precede a pivot. For every n ≥ 3, with g = n²−1 and k = n²−n−1: (i) 2 ≤ k < g; (ii) there is a bijection between the nodes of Y(g,k) and of Y(8,5) under which edges, even pivots and odd pivots correspond (both directions), i.e. Y(g,k) ≃ Y(8,5) in the sense of Definition 4; (iii) Y(g,k) has exactly 9 nodes. With 'precede' read as 'is a direct predecessor of': (iv) the same isomorphism holds and (v) Y(g,k) has exactly 8 nodes. The proof shows that H(g,k) = Y(g,k) is an explicit 9-node, 17-edge graph on [[0,0]], [0,0], [0,v], [v,0], [v,v], [u,u], [u,w], [w,u], [w,w] with u = n−2, v = n(n−2), w = n²−n−2, which is Y(8,5) at n = 3.

Lean declaration in `_root_`

```lean
∀ n : ℕ, 3 ≤ n → (2 ≤ n ^ 2 - n - 1 ∧ n ^ 2 - n - 1 < n ^ 2 - 1) ∧ (∃ φ : {x // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} ≃ {x // InY 8 5 x}, ∀ x y, (Step (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 y.1 ↔ Step 8 5 (φ x).1 (φ y).1) ∧ (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧ (OddPivot (n ^ 2 - 1) (n ^ 2 - n - 1) x.1 ↔ OddPivot 8 5 (φ x).1)) ∧ Nat.card {x // InY (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 9 ∧ (the same isomorphism statement with InYd) ∧ Nat.card {x // InYd (n ^ 2 - 1) (n ^ 2 - n - 1) x} = 8, where x : Option (ℕ × ℕ) (none = starting node), Step g k x y := ∃ p q s t A a, (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧ A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g, InH = ReflTransGen (Step g k) none, EvenPivot x := ∃ r, x = some (r, r), OddPivot g k x := ∃ r s, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r)), InY g k x := InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨ ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ TransGen (Step g k) x y), and InYd uses Step g k x y in place of TransGen
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every n ≥ 3. The independent checker computes H(g,k) from the source's equations (2) by brute force over all digit pairs for 3 ≤ n ≤ 14 and over the exact window of the digit A for 14 < n ≤ 200. It confirms the 9 nodes, the 17 edges and their unique labels, the key congruence s − n q = g (p − n t − A + (n−1) a) on every edge, the pivot classes, the node counts 9 and 8 under the two readings of 'precede', and that renaming 0, u, v, w to 0, 1, 3, 4 is a pivot-preserving isomorphism onto the brute-force Y(8,5) under both readings; an independent backtracking search finds the isomorphism for n ≤ 14.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-young-graph-y85-family"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
