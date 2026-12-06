# An unbounded gap in double total domination

**Counterexample** · Verified 2026-12-06 · LuminaBench

Two cliques joined by paths give a connected graph in which every vertex is needed for double total domination. The 20-vertex example needs all 20, while its double domination number and independence number add up to 19. The gap grows without bound as the cliques grow.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Abel Cabrera-Martínez and Frank A. Hernández-Mira in [New Bounds on the Double Total Domination Number of Graphs](https://link.springer.com/content/pdf/10.1007/s40840-021-01200-0.pdf) (Section 3, Open Problems, item (a), printed p. 451. Published online in 2021 and in volume 45 (2022) of the Bulletin of the Malaysian Mathematical Sciences Society.).

## Exact statement

For each r ≥ 5 there is a connected simple graph on 4r vertices of minimum degree two whose double total domination number exceeds the sum of its double domination number and independence number by r − 4.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves that the gap exceeds every prescribed integer for a family of finite simple graphs. An independent checker enumerates all 1,048,576 vertex subsets of the 20-vertex graph, tests orders 8, 12 and 16, and checks family witnesses for clique sizes 2 through 100.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cabrera-hernandez-double-domination"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
