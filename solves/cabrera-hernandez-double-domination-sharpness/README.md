# Graphs attaining the double total domination bound

**Proof** · Verified 2026-12-06 · LuminaBench

The authors asked whether the sum of two domination numbers can exactly equal the double total domination number. A graph on fourteen vertices attains the bound with values 8, 6 and 14. Joining more paths gives connected examples of arbitrarily large order.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Abel Cabrera-Martínez and Frank A. Hernández-Mira in [New Bounds on the Double Total Domination Number of Graphs](https://link.springer.com/content/pdf/10.1007/s40840-021-01200-0.pdf) (Section 3(b), printed page 451, the equality question for Theorem 2 on page 446. Published online in 2021 and in volume 45 (2022).).

## Exact statement

Theorem 2 is sharp on a connected family with exact parameters 14r, 8r, and 6r. The Lean theorem proves the requested existence directly by checking the three minima in the 14-vertex instance.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent checker enumerates all 16,384 subsets of the 14-vertex graph, tests all 48 local path masks and checks the family witnesses through 1,400 vertices.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cabrera-hernandez-double-domination-sharpness"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
