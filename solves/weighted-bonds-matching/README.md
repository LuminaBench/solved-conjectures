# Failure of log-concavity for weighted bond polynomials minus graph associahedron h-polynomials

**Counterexample** · Verified 2026-11-29 · LuminaBench

Cone over sufficiently many disjoint copies of a high-girth six-regular graph. The first three coefficients of the proposed difference violate log-concavity.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Rafael S. González D'León and Michelle L. Wachs in [Weighted bond posets and a new chromatic symmetric function](https://arxiv.org/abs/2608.08692v2) (Section 4.2, Conjecture 4.16, with log-concavity as defined in (7.5).).

## Exact statement

There exists a finite connected simple graph for which the coefficients of the signed weighted bond Möbius polynomial minus the graph associahedron h-polynomial satisfy d₁² < d₀d₂.

Lean declaration in `_root_`

```lean
  ¬ ∀ n g i : ℕ, (f n g (i+1))^2 ≥ f n g i * f n g (i+2)
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The kernel verifies the cone reduction, high-girth existence, pseudoforest identity and strict matching estimate. Independent exact enumeration checks the triangle, signed support multiplicities, matching recurrences and strict rational margins.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/weighted-bonds-matching"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
