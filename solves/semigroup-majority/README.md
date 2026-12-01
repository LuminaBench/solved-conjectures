# An internal majority at every fixed Frobenius number

**Proof** · Verified 2026-12-01 · LuminaBench

At every positive Frobenius number, more numerical semigroups have a child in the full numerical-semigroup tree than have none.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Mario Casas, José A. Madrid, and J. C. Rosales in [Internal numerical semigroups](https://arxiv.org/abs/2608.19984v1) (Conjecture 25 on page 10, with Table 2 on page 11 and the tree in Proposition 2.).

## Exact statement

For each positive Frobenius number, the number of internal numerical semigroups is strictly larger than the number of leaves.

Lean declaration in `_root_`

```lean
∀ f : ℕ, 1 ≤ f → countAt f true > countAt f false
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean counts weighted membership windows and bounds the omitted multiplicities. The independent integer checker enumerates all 63 window sums and 54 strict margins.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/semigroup-majority"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
