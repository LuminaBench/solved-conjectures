# Five families of Young graphs isomorphic to Y(11,7)

**Proof** · Verified 2026-12-11 · LuminaBench

A (g,k) reverse multiple is a number whose base-g digits, reversed, give k times the number (1089 x 9 = 9801 in base 10). Young and Sloane encode all of them in a directed graph whose nodes are pairs of carries, and Kendrick's Young graph Y(g,k) keeps the part of it that leads to special 'pivot' nodes. Kendrick conjectured in 2014 that five infinite families of bases and multipliers, one of them quadratic in n, all give Young graphs with the same shape as Y(11,7). This is true. In each family the whole graph can be written down explicitly: 5 nodes and 9 edges, with node values and edge labels that are polynomials in n, and the same arrows in every family. In four families a simple identity between g and k fixes the second digit on each edge; in the fifth, where g and k are both even, a parity argument and the identity 3k - g = 4 do the same job.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et al.](https://arxiv.org/abs/1410.0106v3) (Conjecture 2 (Section 6.1), physical page 21 of arXiv v3, with the definitions of Section 2 (pages 3-5) and Definition 4 (pages 7-8). Version of record: J. Integer Sequences 18 (2015), Article 15.9.7, Conjecture 38; arXiv v1 and v2 number it Conjecture 3.).

## Exact statement

For 2 ≤ k < g, a node [p,q] has an edge to [s,t] iff some label (A,a) with 0 ≤ A,a ≤ g−1 and 0 ≤ s,t ≤ k−1 satisfies k a + q = A + t g and k A + s = a + p g; the starting node [[0,0]] acts as p = q = 0 with A, a ≠ 0 and has no incoming edges. H(g,k) is the set of nodes reachable from [[0,0]]. Even pivots are the nodes [x,x], odd pivots the nodes [r,s] with an edge to [s,r]. Y(g,k) keeps the nodes of H(g,k) that are pivots or have a directed path to a pivot. For every n ≥ 0 and each (g,k) among Y(2(n+2)(n+3)−1, 2(n+2)²−1), Y(23+20n, 13+12n), Y(23+15n, 17+10n), Y(26+12n, 10+4n), Y(11+6n, 7+3n): (i) 2 ≤ k < g; (ii) there is a bijection between the nodes of Y(g,k) and of Y(11,7) under which edges, even pivots and odd pivots correspond (both directions), i.e. Y(g,k) ≃ Y(11,7) in the sense of Definition 4; (iii) Y(g,k) has exactly 5 nodes. The proof shows that H(g,k) = Y(g,k) is the explicit 5-node, 9-edge graph on [[0,0]], P = [p1,q1], P' = [q1,p1], R = [k−1,k−1], [0,0] with [p1,q1] = [n+1, 2n²+7n+5], [3n+3, 9n+9], [2n+2, 8n+14], [n+1, 3n+8], [n+1, 2n+5] respectively.

Lean declaration in `_root_`

```lean
∀ n : ℕ, (each of the five conjuncts, for (g, k) = (2 * (n + 2) * (n + 3) - 1, 2 * (n + 2) ^ 2 - 1), (23 + 20 * n, 13 + 12 * n), (23 + 15 * n, 17 + 10 * n), (26 + 12 * n, 10 + 4 * n), (11 + 6 * n, 7 + 3 * n)): (2 ≤ k ∧ k < g) ∧ (∃ φ : {x // InY g k x} ≃ {x // InY 11 7 x}, ∀ x y, (Step g k x.1 y.1 ↔ Step 11 7 (φ x).1 (φ y).1) ∧ (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧ (OddPivot g k x.1 ↔ OddPivot 11 7 (φ x).1)) ∧ Nat.card {x // InY g k x} = 5, where x : Option (ℕ × ℕ) (none = starting node), Step g k x y := ∃ p q s t A a, (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧ A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g, InH = ReflTransGen (Step g k) none, EvenPivot x := ∃ r, x = some (r, r), OddPivot g k x := ∃ r s, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r)), InY g k x := InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨ ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ TransGen (Step g k) x y)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every n ≥ 0 and all five families. The independent checker computes H(g,k) from the source's equations (2) by brute force over all digit pairs for small n (up to n = 14-30 by family) and over the exact window of the digit A up to n = 150 (quadratic family) and n = 500-800 (linear families). It confirms the 5 nodes, the 9 edges and their unique labels, on every edge k s + q + (k²−1) A = g (t + k p), the window, a ≡ μ (q − A) mod g (μ k + 1 = ν g) in four families and the identities 4a − 3A + 3q = g X, 4A − 3a + 3s = g Y with |X|, |Y| < 7 in the family (26+12n, 10+4n), the reversal symmetry of the table, the pivot classes, the node count 5, and that the explicit map is a pivot-preserving isomorphism onto the brute-force Y(11,7); an independent backtracking search finds the isomorphism whenever brute force is used.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-young-graph-y11-7-families"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
