# The minimum alphabet for an iterated Beatty word

**Proof** · Verified 2026-12-05 · LuminaBench

Start by multiplying each positive integer by the square root of two and rounding down. Repeat the operation, then record the differences. A replacement rule using four letters generates the resulting word. A signed count of its letters explains why three cannot suffice.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Michel Dekking in [Morphic words, Beatty sequences and integer images of the Fibonacci language](https://repository.tudelft.nl/file/File_35ce5110-126e-43b8-89cd-931806033b20) (Unnumbered conjecture in the introduction, Theoretical Computer Science 809 (2020), p. 407. The four-letter construction appears as Corollary 19 on p. 417.).

## Exact statement

For A(n)=⌊n√2⌋ and n≥1, no morphism on three letters, iterated from a letter with unbounded word lengths and followed by a letter-to-letter coding, generates the infinite word A(A(n+1))−A(A(n)). Dekking’s published four-letter construction gives the minimum.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent integer square-root checker compares 150,000 raw differences with the four-letter construction, checks 212,132 signed recurrence values, and constructs integer witnesses with signed sum as large as 160.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/dekking-iterated-beatty-minimum-alphabet"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
