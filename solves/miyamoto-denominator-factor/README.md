# A cubic factor of a q-rational denominator with value one at unity

**Counterexample** · Verified 2026-11-30 · LuminaBench

The denominator at 901/8220 contains the irreducible cubic q³ − q + 1. It takes the value one at one, refuting the proposed lower bound for composite denominators.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Kengo Miyamoto in [Cyclotomic factors and irreducibility of the denominators of q-deformed rational numbers](https://arxiv.org/abs/2609.33703v1) (Section 4.3, Question 4.9, arXiv:2609.33703v1).

## Exact statement

Miyamoto asks whether every irreducible noncyclotomic factor with positive leading coefficient of a reduced q-rational denominator takes a value at least two at one.

Lean declaration in `_root_`

```lean
  ¬ ∀ (r : ℤ) (s : ℕ), 0 < s → Nat.Coprime r.natAbs s →
    ∀ (cs : List ℕ), cs ≠ [] → (∀ c ∈ cs, 2 ≤ c) →
    (pairValue cs).2.eval 1 = (s : ℤ) →
    (∃ t : ℤ, r = (pairValue cs).1.eval 1 + t * (s : ℤ)) →
    ∀ f : ℤ[X], Irreducible f → f ∣ (pairValue cs).2 → 0 < f.leadingCoeff →
      (∀ n : ℕ, 0 < n → f ≠ cyclotomic n ℤ) → 2 ≤ f.eval 1
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the continued-fraction recurrence, quotient residues, irreducibility and exclusion of cyclotomic factors. An independent Python replay reconstructs the denominator by Stern–Brocot steps and rejects two mutations.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/miyamoto-denominator-factor"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
