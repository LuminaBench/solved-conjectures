# A six-vertex obstruction to common cover transitivity in the eight-cube

**Disproved** · Verified 2026-11-30 · LuminaBench

Two five-point subsets in the eight-cube have the same shape and differ by one vertex. No symmetry of their six-point union exchanges their two deletions. A Hamming-distance witness distinguishes the two missing vertices.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Hemminger, Aaron Landesman, and Zijian Yao in [Peckness of Edge Posets](https://arxiv.org/abs/1501.04540v2) (Question 6.6 and Definition 1.4).

## Exact statement

Does the full linear symmetry group of the n-cube act common-cover transitively on the Boolean lattice of its vertices?

Lean declaration in `_root_`

```lean
¬ ∀ n : ℕ, ∀ Z : Finset (Fin n → Bool), ∀ a ∈ Z, ∀ b ∈ Z,
    (∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      (Z.erase a).image (fun v i => Bool.xor (v (p i)) (m i)) = Z.erase b) →
    ∃ (p : Equiv.Perm (Fin n)) (m : Fin n → Bool),
      Z.image (fun v i => Bool.xor (v (p i)) (m i)) = Z ∧
      (fun i => Bool.xor (a (p i)) (m i)) = b
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the coordinate rotation, proves that signed coordinate permutations preserve Hamming distance, and rules out every possible image of the distinguishing cube vertex. The independent checker exhausts all 256 distance profiles.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cube-cover-transitivity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
