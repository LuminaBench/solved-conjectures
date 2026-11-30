# Recovering a labelled perfect matching from its degree sequences

**Proof** · Verified 2026-11-30 · LuminaBench

Yes. Prefix-to-suffix edge counts identify the partner of every vertex from the family of realizable ordered degree sequences.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Joseph Briggs, Jessica McDonald, and Songling Shan in [Degree sequences realizing labelled perfect matchings](https://arxiv.org/abs/2510.01110v1) (Conjecture 12, physical page 15; definition of the preorder on page 11).

## Exact statement

If the same weakly decreasing degree sequences can realize each of two labelled perfect matchings, must the matchings coincide?

Lean declaration in `_root_`

```lean
∀ (n : ℕ) (p q : ℕ → ℕ),
    let matching := fun (m : ℕ → ℕ) => ∀ i < n, m i < n ∧ m (m i) = i ∧ m i ≠ i
    let realizes := fun (m d : ℕ → ℕ) =>
      ∃ g : ℕ → Finset ℕ, ∀ i < n,
        g i ⊆ Finset.range n ∧ i ∉ g i ∧ (∀ j < n, j ∈ g i ↔ i ∈ g j) ∧
        m i ∈ g i ∧ (g i).card = d i
    matching p → matching q →
    (∀ d : ℕ → ℕ, (∀ i < n, ∀ j < n, i ≤ j → d j ≤ d i) →
      (realizes p d ↔ realizes q d)) →
    ∀ i < n, p i = q i
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the result for every order. An independent checker enumerates all simple graphs at orders zero, two, four and six and verifies both published separations in Figure 2.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/matching-cut-profiles"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
