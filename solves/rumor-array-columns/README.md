# Unequal residue frequencies in a column of a rumor array

**Disproof** · Verified 2026-12-05 · LuminaBench

In column 2,200 of the rumor array with multiplier 2,183, the counts of entries congruent to zero and one modulo eleven differ by 577 over a reduced period. The discrepancy persists over the full period and for arbitrarily large multipliers.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Bruce Dearden, Joel Iiams, and Jerry Metzger in [Rumor Arrays](https://cs.uwaterloo.ca/journals/JIS/VOL16/Dearden/dearden4.pdf) (Conjecture 5, Journal of Integer Sequences 16 (2013), Article 13.9.3, p. 7.).

## Exact statement

For every bound on the multiplier there is a larger multiplier for which the transformed diagonal subgroup has two last-coordinate values of different multiplicities. The same column, 2,200, works throughout.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A carry-free integer transfer computes both frequencies exactly. A separate Boolean transfer verifies the two parities, and two small intervals are checked directly over their entire periods.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/rumor-array-columns"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
