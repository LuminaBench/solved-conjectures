# Eventual periodicity of two-heap MINNIE nim-values

**Proof** · Verified 2026-12-05 · LuminaBench

Fix a positive heap size in two-heap MINNIE. As the other heap grows, the full sequence of nim-values eventually repeats. The zero row and column instead list the natural numbers in order.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Todd Mullen and Richard Nowakowski in [The Self-Referential Impartial Game MINNIE](https://math.colgate.edu/~integers/ug8/ug8.pdf) (Question 11, second sentence, INTEGERS 20 (2020), article G8, p. 9. Table 6 on p. 10 includes the boundary.).

## Exact statement

For every nonnegative heap size a, row a is eventually periodic if and only if a is positive. The same equivalence holds for column a.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A separate mex table checks 154,000 positive positions, 84 printed values including the boundary, and eventual repetition on the tested range for all 14 positive rows.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/minnie-nim-value-periodicity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
