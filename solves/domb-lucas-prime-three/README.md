# A counterexample to a Domb–Lucas congruence at the prime three

**Counterexample** · Verified 2026-11-27 · LuminaBench

At the allowed prime 3, the first weighted Domb sum is 312. It leaves remainder 6 when divided by 9.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [A new kind of numbers and related congruences](https://arxiv.org/abs/2607.07638v3) (§4, Conjecture 4.1(i), first implication).

## Exact statement

For every odd prime $p$, the conjecture predicts divisibility by $p^2$ of the Domb sum weighted by the Lucas sequence with starting values 0 and 1 whenever either character at 3 or 13 is positive. At $p=3$ the second character is positive and the sum is $0+4+308=312$, which is $6$ modulo $9$. This refutes the conjunction in version 3.

Lean declaration in `_root_`

```lean
theorem result :
  ¬ (∀ p : ℕ, p.Prime → Odd p →
    let s := fun a b : ℤ => ∑ k ∈ Finset.range p, (f k : ℤ) * g a b k
    let x := jacobiSym (p : ℤ) 3
    let y := jacobiSym (p : ℤ) 13
    ((x = 1 ∨ y = 1) → (p : ℤ)^2 ∣ s 0 1) ∧
    ((x = 1 ∧ y = 1) → (p : ℤ)^3 ∣ s 0 1) ∧
    (jacobiSym (p : ℤ) 39 = -1 → (p : ℤ)^2 ∣ s 2 11))
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Python independently rebuilds the Domb values by a three-term recurrence, the Lucas weights by a binomial formula, and the character by enumerating squares modulo 13.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/domb-lucas-prime-three"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
