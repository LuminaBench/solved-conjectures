# The missing residue class in a restricted partition count

**Counterexample** · Verified 2026-12-02 · LuminaBench

The conjectured formula counts 73 terms where there are 85. Six orderings of three different parts can all pass the same residue test. This explains the discrepancy and gives the corrected count.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Emre Güday and Murat Sahin in [Linear Recurrence Relations Satisfied by the General Conditional Sequences](https://math.colgate.edu/~integers/aa5/aa5.pdf) (Conjecture 2, printed page 18. Example 5 and equation (13), pages 16–18.).

## Exact statement

The conjectured formula counts 73 terms where there are 85. Six orderings of three different parts can all pass the same residue test. This explains the discrepancy and gives the corrected count.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

1,080 parameter pairs, 820 failures and 85 distinct positive monomials at m=12 and d=18. The corrected formula passes the full independent census.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ternary-partition-count"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
