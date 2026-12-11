# The Young graphs Y((n^2+n)t+n, n^2 t+n-1) are all isomorphic to Y(14,3)

**Proof** · Verified 2026-12-11 · LuminaBench

A (g,k) reverse multiple is a number whose base-g digits, reversed, give k times the number (1089 x 9 = 9801 in base 10). Young and Sloane encode all of them in a directed graph whose nodes are pairs of carries, and Kendrick's Young graph Y(g,k) keeps the part of it that leads to special 'pivot' nodes. Kendrick conjectured in 2014 that a two-parameter family of bases (n^2+n)t+n and multipliers n^2 t+n-1 always gives a Young graph with the same shape as Y(14,3). This is true. Because (n+1)k + 1 = n g, the first digit on each step fixes the second, and only up to three first digits are possible. Working through seven nodes gives the whole graph explicitly: 7 nodes and 11 edges, with node values and edge labels that are polynomials in n and t. The graph is the same for all t, n >= 2, and at t = n = 2 it is Y(14,3). In passing, the source's Figure 3 caption lists [2,1] as an odd pivot of Y(14,3); computed from the definitions it is [1,2].

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et al.](https://arxiv.org/abs/1410.0106v3) (Conjecture 4 (Section 6.1), physical page 21 of arXiv v3, with the definitions of Section 2 (pages 3-5), Definition 4 (pages 7-8) and Figure 3 (Y(14,3), page 8). Version of record: J. Integer Sequences 18 (2015), Article 15.9.7, Conjecture 40; arXiv v1 and v2 number it Conjecture 5.).

## Exact statement

For 2 ≤ k < g, a node [p,q] has an edge to [s,T] iff some label (A,a) with 0 ≤ A,a ≤ g−1 and 0 ≤ s,T ≤ k−1 satisfies k a + q = A + T g and k A + s = a + p g; the starting node [[0,0]] acts as p = q = 0 with A, a ≠ 0 and has no incoming edges. H(g,k) is the set of nodes reachable from [[0,0]]. Even pivots are the nodes [x,x], odd pivots the nodes [r,s] with an edge to [s,r]. Y(g,k) keeps the nodes of H(g,k) that are pivots or have a directed path to a pivot. For all t ≥ 2 and n ≥ 2, with g = (n²+n)t+n and k = n²t+n−1: (i) 2 ≤ k < g; (ii) there is a bijection between the nodes of Y(g,k) and of Y(14,3) under which edges, even pivots and odd pivots correspond (both directions), i.e. Y(g,k) ≃ Y(14,3) in the sense of Definition 4; (iii) Y(g,k) has exactly 7 nodes. The proof shows that H(g,k) = Y(g,k) is the explicit 7-node, 11-edge graph on [[0,0]], [n(t−1), n²t−1], [n−1, W], [W, n−1], [k−1, k−1], [n²t−1, n(t−1)], [0,0] with W = n²t − nt + 2n − 2.

Lean declaration in `_root_`

```lean
∀ t n : ℕ, 2 ≤ t → 2 ≤ n → (2 ≤ n ^ 2 * t + n - 1 ∧ n ^ 2 * t + n - 1 < (n ^ 2 + n) * t + n) ∧ (∃ φ : {x // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} ≃ {x // InY 14 3 x}, ∀ x y, (Step ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 y.1 ↔ Step 14 3 (φ x).1 (φ y).1) ∧ (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧ (OddPivot ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x.1 ↔ OddPivot 14 3 (φ x).1)) ∧ Nat.card {x // InY ((n ^ 2 + n) * t + n) (n ^ 2 * t + n - 1) x} = 7, where x : Option (ℕ × ℕ) (none = starting node), Step g k x y := ∃ p q s t A a, (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧ A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g, InH = ReflTransGen (Step g k) none, EvenPivot x := ∃ r, x = some (r, r), OddPivot g k x := ∃ r s, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r)), InY g k x := InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨ ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ TransGen (Step g k) x y)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for all t, n ≥ 2. The independent checker computes H(g,k) from the source's equations (2) on 590 pairs (t, n) (all 2 ≤ t ≤ 25, 2 ≤ n ≤ 12, and the lines n = 2, t ≤ 200; n = 3, t ≤ 100; t = 2, n ≤ 60; t = 3, n ≤ 40), by brute force over all digit pairs when g ≤ 300 and over the exact window of the digit A otherwise. It confirms the 7 nodes, the 11 edges and their unique labels, (n+1)k + 1 = n g and on every edge a ≡ (n+1)(q − A) mod g, k s + q + (k²−1) A = g (T + k p) and the window, the reversal symmetry of the table, the pivot classes, the node count 7, and that the explicit map is a pivot-preserving isomorphism onto the brute-force Y(14,3); an independent backtracking search finds the isomorphism whenever brute force is used. It also confirms that the odd pivots of Y(14,3) are [1,0], [1,2], [2,2], [0,0].

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-young-graph-y14-3-family"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
