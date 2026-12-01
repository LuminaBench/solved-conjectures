# The Ferrers diagram polytope has the face lattice of a product of triangles

**Proved** · Verified 2026-12-01 · LuminaBench

The source describes the vertices of a Ferrers diagram polytope. The same words label the vertices of a product of triangles, and the correspondence preserves every face inclusion in both directions.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Hugo Beeloo-Sauerbier Couvée and Alessandro Neri in [Irreducible Ferrers diagrams in the Etzion-Silberstein conjecture](https://arxiv.org/abs/2604.27868v1) (Conjecture 5.28, using the linear model in equation (11) and the vertices in Proposition 5.25).

## Exact statement

For every d ≥ 3, the polytope P_d is combinatorially equivalent to the Cartesian product of d − 2 triangles.

Lean declaration in `_root_`

```lean
∀ k : ℕ, 1 ≤ k → Nonempty (↥(cells k true) ≃o ↥(cells k false))
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean constructs witnesses for arbitrary coordinate cuts in the source’s affine model and proves the complete face orders isomorphic for all dimensions. Independently, exact rational elimination checks every feasible basic solution and the full face incidences through four factors.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ferrers-triangle-faces"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
