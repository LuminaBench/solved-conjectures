# Efficient domination on every six-row grid

**Proof** · Verified 2026-12-02 · LuminaBench

On any rectangle six cells high one can mark cells so that each unmarked cell has exactly one marked neighbor and each marked cell has at most one. A repeatable four-column pattern supplies all lengths.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Jason T. Hedetniemi, Kevin D. Hedetniemi, Sandra M. Hedetniemi, and Stephen T. Hedetniemi in [1,2-efficiency in grid graphs](https://combinatorialpress.com/article/um/volume%20124/12-efficiency-in-grid-graphs.pdf) (Problem 5.10, printed page 183).

## Exact statement

Both six-row grid families of widths 7k+3 and 7k+5 admit a 1,2-efficient dominating set for every nonnegative k. The explicit construction also covers every other positive width.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the local neighbor rule, the four-column extension and the required base cases. An independent transfer enumerator accepts all widths through 300, and a direct coordinate checker tests the supplied constructions.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/six-row-grids"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
