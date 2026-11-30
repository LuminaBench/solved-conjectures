# Small pair bases in every faithful action of the alternating group on five letters

**Disproved** · Verified 2026-11-30 · LuminaBench

Every faithful action of A₅ in degree at least six admits a base of at most three unordered pairs. Two pairs suffice in degree five, and no smaller faithful degree exists. This disproves the conjecture in all degrees for a single group.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Stuart Margolis and John Rhodes in [Bases of Permutation Groups and Boolean Representable Simplicial Complexes](https://arxiv.org/abs/2602.12912v2) (Section 5, Conjecture 5.3 (version 2), the degree convention and the definition of a base).

## Exact statement

Does every finite nonabelian simple group have a faithful permutation representation of degree n in which every base on two-element subsets has more than ⌊n/2⌋ elements?

Lean declaration in `_root_`

```lean
¬ ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
    (∃ g h : G, g*h ≠ h*g) → ∃ (n : ℕ) (ρ : G →* Equiv.Perm (Fin n)),
      Function.Injective ρ ∧ ∀ B : Finset (Finset (Fin n)),
        (∀ e ∈ B, e.card = 2) →
        (∀ g : G, (∀ e ∈ B, e.map (ρ g).toEmbedding = e) → g = 1) →
        n/2 < B.card
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves a general prime-factor bound for point bases and converts four points into three pairs. The independent checker verifies all 60 permutations in each of the natural degree-five and degree-six actions and checks the subgroup-order descent combinatorially.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/pair-action-bases"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
