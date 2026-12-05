# Eventual periodicity in three-heap Amalgamation Nim

**Proof** · Verified 2026-12-05 · LuminaBench

In Amalgamation Nim a player can remove coins from one heap or merge two heaps. With one heap fixed, all losing pairs of other heap sizes eventually repeat under a common shift. A bounded memory of earlier losing pairs determines the next one.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by S. C. Locke and B. Handley in [Amalgamation Nim](https://math.colgate.edu/~integers/vg2/vg2.pdf) (Section 7, INTEGERS 21 (2021), G2, p. 13; the definition of L(j) is on p. 4.).

## Exact statement

For every fixed heap size j, the unordered pair set L(j) of normal-play losing three-heap positions is a finite set of exceptions together with finitely many diagonally periodic rays. A least positive period exists.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent unrestricted move recursion checks 42,320 positions. Exact finite state repetitions certify 20 row periods, including periods 2,880 at heap 12 and 11,520 at heap 13.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/amalgamation-nim-row-periodicity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
