# An obstruction to nested optimal sets in powers of a graph join

**Counterexample** · Verified 2026-12-25 · LuminaBench

Join two disjoint paths to two disjoint triangles by adding all edges between the two groups. In the Cartesian square of this 11-vertex network, every best choice of six vertices sticks out of a five-by-five box. Every best choice of 25 fits inside one. A placement that is optimal at every size is therefore impossible.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Nikola Kuzmanovski in [Towards a Complete Local-Global Principle](https://arxiv.org/abs/2401.08299v1) (Conjecture 4.2, Order 42 (2025), p. 835, with the join defined on p. 834. Preprint Conjecture 3.2 on p. 5.).

## Exact statement

Let X be the disjoint union of paths on three and two vertices, and Y a disjoint union of two triangles. In the Cartesian square of their join Z₂, no induced-edge maximizing 6-set lies inside a maximizing 25-set. This refutes Kuzmanovski’s Conjecture 4.2 (preprint 3.2) at n = 2 and d = 2. The published calculation for Z₃ concerns a different graph.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the counterexample at n = d = 2 from the journal’s graph definition. The independent checker covers all 2,048 base subsets and 1,232 square shapes at the two sizes. The additional argument for all higher powers in the paper uses a separate 8,008-partition calculation outside the Lean theorem.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/joined-triangles"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
