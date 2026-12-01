# A vertex-transitive counterexample for intersecting graph families

**Disproved** · Verified 2026-12-01 · LuminaBench

A connected vertex-transitive graph on 40 vertices occurs in the intersection of every two members of a family more than twice as large as the family obtained by fixing one labelled copy.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Yijia Fang and Hao Huang in [Extremal K_t-intersecting graph families for large t](https://arxiv.org/abs/2611.27793v1) (Question 7.1, pages 21–22).

## Exact statement

Does vertex transitivity characterize connected graphs H for which every H-intersecting family on n vertices has density at most 2^(-e(H)) for all n at least |V(H)|?

Lean declaration in `_root_`

```lean
¬ (∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((∀ (W : Type) [Fintype W], Fintype.card V ≤ Fintype.card W →
      let good := fun F : Finset (SimpleGraph W) =>
        ∀ A ∈ F, ∀ B ∈ F, ∃ e : V ↪ W,
          ∀ u v, H.Adj u v → A.Adj (e u) (e v) ∧ B.Adj (e u) (e v)
      let bound := 2 ^ (Nat.choose (Fintype.card W) 2 - Nat.card ↥H.edgeSet)
      (∀ F, good F → F.card ≤ bound) ∧ ∃ F, good F ∧ F.card = bound) ↔
    ∀ u v, ∃ e : H ≃g H, e u = v))
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the full negation using relative permutation cycle types. An independent checker constructs 627 ladder embeddings and verifies the 720 edges of every image.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/transitive-graph-intersections"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
