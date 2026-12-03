# Two-rainbow domination on the generalized Petersen graphs P(5k,2k)

**Proof** · Verified 2026-12-03 · LuminaBench

Every vertex left empty must see both colors on its neighbors. Ten possible local patterns explain precisely when the lowest weight is attainable. Ten repeatable colorings establish the conjectured upper bounds for every graph in the family.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Rija Erveš and Janez Žerovnik in [On 2-Rainbow Domination Number of Generalized Petersen Graphs P(5k,k)](https://res.mdpi.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf) (Symmetry 13 (2021), article 809, p. 11, Conjecture 2, equations (3) and (4).).

## Exact statement

For every k≥3, the 2-rainbow domination number of P(5k,2k) equals 4k for k≡4,6 mod 10, equals 4k+1 for k≡1,3, lies between 4k+1 and 4k+2 for k≡0,5,7,8,9, and between 4k+1 and 4k+3 for k≡2.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the full source statement from the raw vertex labels. A separate checker tests 1,000 widths and 5,025,000 vertices, enumerates 59,049 complete column assignments, and searches exact covers of the uncompressed graphs for all 20 widths from 3 to 22.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/twisted-petersen-rainbow"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
