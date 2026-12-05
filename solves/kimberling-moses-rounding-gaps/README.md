# Five gaps in an advanced complementary sequence

**Proof** · Verified 2026-12-05 · LuminaBench

Mark the positions where the irregular term of the complementary sequence takes its lower value. The distances between consecutive marks are precisely one through five. Two fixed residue classes guarantee a mark within the next five positions.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Clark Kimberling and Peter J. C. Moses in [Complementary Equations with Advanced Subscripts](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf) (Conjecture 18, Journal of Integer Sequences 24 (2021), Article 21.3.3, p. 15.).

## Exact statement

In the increasing positive complementary pair satisfying b(0)=1 and a(n)=b(n)+b(2n), the differences of successive indices i with b(3i+1)=4i+2 form exactly the set {1,2,3,4,5}.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker constructs 100,000 source terms directly, compares 66,666 full irregular positions with the indicator, and checks both forced residue classes through a million indices.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kimberling-moses-rounding-gaps"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
