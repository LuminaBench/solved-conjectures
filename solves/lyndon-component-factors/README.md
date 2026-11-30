# Connected components are subproducts of the Lyndon factorization

**Proof** · Verified 2026-11-30 · LuminaBench

Each connected component consists of all positions of an exact set of whole Lyndon factors. Keeping those factors in their original order gives a word representing the component. The proof works for any finite ordered alphabet and any factorization into Lyndon words.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Hossein Teimoori Faal in [On Lyndon-Word Representable Graphs](https://arxiv.org/abs/2205.13752v1) (Section 2.2, Question 1 on connected components).

## Exact statement

Is each connected component of the graph of a word represented by an ordered subproduct of its Lyndon factors?

Lean declaration in `_root_`

```lean
∀ (h : ℕ) (m : Fin h → ℕ) (w : Fin h → ℕ → ℕ),
    (∀ j, 0 < m j) →
    (∀ j i, 0 < i → i < m j → ∃ k, i+k < m j ∧
      (∀ t < k, w j t = w j (i+t)) ∧ w j k < w j (i+k)) →
    let R := fun x y : (Σ j : Fin h, Fin (m j)) =>
      (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)) ∧ w x.1 x.2 < w y.1 y.2
    ∀ v, ∃ S : Finset (Fin h), ∀ j (i : Fin (m j)), Relation.EqvGen R v ⟨j,i⟩ ↔ j ∈ S
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the component membership equivalence for every position of every selected factor, using the strict suffix characterization of Lyndon words. The independent checker compares graph components with Duval factorizations for every ternary word through length seven.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/lyndon-component-factors"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
