# The Young graphs Y(17+30n, 14+25n) are all isomorphic to Y(36,10)

**Proof** · Verified 2026-12-11 · LuminaBench

A (g,k) reverse multiple is a number whose base-g digits, reversed, give k times the number (1089 x 9 = 9801 in base 10). Young and Sloane encode all of them in a directed graph whose nodes are pairs of carries, and Kendrick's Young graph Y(g,k) keeps the part of it that leads to special 'pivot' nodes. Kendrick conjectured in 2014 that for every n >= 2 the Young graph for base 17+30n and multiplier 14+25n has the same shape as Y(36,10). This is true. Because 5g - 6k = 1, only up to three digit values are possible on each step, and the next carry is fixed modulo g. Working through eleven nodes gives the whole graph explicitly: 11 nodes and 15 edges, with node values and edge labels that are linear in n. The graph is the same for every n >= 2, and an explicit renaming maps it onto Y(36,10).

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by L. H. Kendrick in [Young Graphs: 1089 et al.](https://arxiv.org/abs/1410.0106v3) (Conjecture 5 (Section 6.1), physical page 21 of arXiv v3, with the definitions of Section 2 (pages 3-5) and Definition 4 (pages 7-8). Version of record: J. Integer Sequences 18 (2015), Article 15.9.7, Conjecture 41; arXiv v1 and v2 number it Conjecture 6.).

## Exact statement

For 2 ≤ k < g, a node [p,q] has an edge to [s,t] iff some label (A,a) with 0 ≤ A,a ≤ g−1 and 0 ≤ s,t ≤ k−1 satisfies k a + q = A + t g and k A + s = a + p g; the starting node [[0,0]] acts as p = q = 0 with A, a ≠ 0 and has no incoming edges. H(g,k) is the set of nodes reachable from [[0,0]]. Even pivots are the nodes [x,x], odd pivots the nodes [r,s] with an edge to [s,r]. Y(g,k) keeps the nodes of H(g,k) that are pivots or have a directed path to a pivot. For every n ≥ 2, with g = 17+30n and k = 14+25n: (i) 2 ≤ k < g; (ii) there is a bijection between the nodes of Y(g,k) and of Y(36,10) under which edges, even pivots and odd pivots correspond (both directions), i.e. Y(g,k) ≃ Y(36,10) in the sense of Definition 4; (iii) Y(g,k) has exactly 11 nodes. The proof shows that H(g,k) = Y(g,k) is an explicit 11-node, 15-edge graph on [[0,0]], [0,0], [5n−3,25n+9], [10n+12,20n+18], [5n−5,15n+1], [4,20n+16], [20n+16,4], [15n+1,5n−5], [20n+18,10n+12], [25n+9,5n−3], [25n+13,25n+13].

Lean declaration in `_root_`

```lean
∀ n : ℕ, 2 ≤ n → (2 ≤ 14 + 25 * n ∧ 14 + 25 * n < 17 + 30 * n) ∧ (∃ φ : {x // InY (17 + 30 * n) (14 + 25 * n) x} ≃ {x // InY 36 10 x}, ∀ x y, (Step (17 + 30 * n) (14 + 25 * n) x.1 y.1 ↔ Step 36 10 (φ x).1 (φ y).1) ∧ (EvenPivot x.1 ↔ EvenPivot (φ x).1) ∧ (OddPivot (17 + 30 * n) (14 + 25 * n) x.1 ↔ OddPivot 36 10 (φ x).1)) ∧ Nat.card {x // InY (17 + 30 * n) (14 + 25 * n) x} = 11, where x : Option (ℕ × ℕ) (none = starting node), Step g k x y := ∃ p q s t A a, (x = some (p, q) ∨ (x = none ∧ p = 0 ∧ q = 0 ∧ A ≠ 0 ∧ a ≠ 0)) ∧ y = some (s, t) ∧ A < g ∧ a < g ∧ s < k ∧ t < k ∧ k * a + q = A + t * g ∧ k * A + s = a + p * g, InH = ReflTransGen (Step g k) none, EvenPivot x := ∃ r, x = some (r, r), OddPivot g k x := ∃ r s, x = some (r, s) ∧ Step g k (some (r, s)) (some (s, r)), InY g k x := InH g k x ∧ (EvenPivot x ∨ OddPivot g k x ∨ ∃ y, (EvenPivot y ∨ OddPivot g k y) ∧ TransGen (Step g k) x y)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the statement for every n ≥ 2. The independent checker computes H(g,k) from the source's equations (2) by brute force over all digit pairs for 2 ≤ n ≤ 14 and over the exact window of the digit A for 14 < n ≤ 300. It confirms the 11 nodes, the 15 edges and their unique labels, on every edge the identities k s + q + (k²−1) A = g (t + k p) and −a − 6A + 6q = g X, −A − 6a + 6s = g Y with |X|, |Y| < 7, the pivot classes, the node count 11, and that the explicit map is a pivot-preserving isomorphism onto the brute-force Y(36,10); an independent backtracking search finds the isomorphism for n ≤ 14. It also confirms that n = 0, 1 fail (Y(17,14) is empty, Y(47,39) has 21 nodes).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kendrick-young-graph-y36-10-family"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
