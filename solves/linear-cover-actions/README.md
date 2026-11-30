# Common cover transitivity for vector subsets and projective subspaces

**Disproved** · Verified 2026-11-30 · LuminaBench

Over the field with five elements, two vectors on the same line give nonswappable singleton deletions in every positive dimension. For the subspace lattice the answer is affirmative over every finite field, including the binary field, by extending a linear isomorphism twice.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Hemminger, Aaron Landesman, and Zijian Yao in [Peckness of Edge Posets](https://arxiv.org/abs/1501.04540v2) (Question 6.8 on both linear actions, with Definitions 1.4 and 6.1).

## Exact statement

Do general linear maps act common-cover transitively on subsets of nonzero vectors, and do projective linear maps act common-cover transitively on the lattice of subspaces?

Lean declaration in `_root_`

```lean
(∀ n : ℕ, 0 < n → ∃ a b : Fin n → ZMod 5, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    (∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b) ∧
    ¬ ∃ f : (Fin n → ZMod 5) ≃ₗ[ZMod 5] (Fin n → ZMod 5), f a = b ∧ f b = a) ∧
  (∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (X Y Z : Submodule K (Fin n → K)),
    X ≤ Z → Y ≤ Z → Nonempty (X ≃ₗ[K] Y) →
    ∃ g : (Fin n → K) ≃ₗ[K] (Fin n → K), Z.map g.toLinearMap = Z ∧ X.map g.toLinearMap = Y)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the nonswappable-pair obstruction in every positive dimension over the field with five elements, and constructs an ambient linear automorphism stabilizing a common subspace and mapping one specified subspace to the other. The independent checker exhausts the 480 invertible matrices and all line pairs of the five-element plane.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/linear-cover-actions"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
