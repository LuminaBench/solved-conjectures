# A connected family exceeding the regularity bound for cover ideals

**Counterexample** · Verified 2026-11-30 · LuminaBench

A connected 38-vertex graph has regularity 36 and h-polynomial degree 18, giving a gap of 18 where the bound is 17. The paper gives a family with unbounded excess.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Jennifer Biermann, Trung Chau, Selvi Kara, Augustine O’Keefe, Joseph Skelton, Gabriel Sosa Castillo, and Dalena Vien in [Realizable (reg, deg h)-Pairs for Cover Ideals via Independence Polynomials](https://arxiv.org/abs/2602.10376v1) (Section 12, Conjecture 12.4, arXiv:2602.10376v1).

## Exact statement

For a connected graph of order n, is the absolute difference between the regularity and the h-polynomial degree of its cover-ideal quotient at most ⌈n/2⌉−2?

Lean declaration in `_root_`

```lean
  ¬ ∀ (K : Type) [Field K] (rows : List ℕ), 2 ≤ rows.length → (network rows).Connected →
    |(regularityValue K rows : ℤ) -
      ((rows.length : ℤ) - 2 - ((shifted rows 0).takeWhile (· == 0)).length)| ≤
      (((rows.length + 1) / 2 : ℕ) : ℤ) - 2
```

## Verification

claude-opus-5-5-medium passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the connected 38-vertex graph, the source cone identity as the cone branch of regularity, and the shifted independence coefficients. Python independently counts ordinary independent sets, checks seven orders, the star control and an edge mutation.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cover-ideal-gap"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-medium. [Return to the catalog](../../README.md).
