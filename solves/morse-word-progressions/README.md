# Extremal monochromatic progressions in binary Morse-like words

**Proof** · Verified 2026-12-03 · LuminaBench

In each of these infinite binary words, the longest equally spaced run of one letter occurs at one of two neighboring block differences. The proof covers every difference in the conjectured range and gives the maximum length in all five cases.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ibai Aedo, Uwe Grimm, Yasushi Nagai, and Petra Staynova in [On long arithmetic progressions in binary Morse-like words](https://arxiv.org/abs/2101.02056v2) (Conjecture 30, arXiv v2, p. 16; Conjecture 35 in Theoretical Computer Science 934 (2022), 65–80.).

## Exact statement

Put Q=p+q and B=Qⁿ for positive p,q and n>2. Over positive differences d≤B+1, a longest monochromatic progression occurs at B−1 when p=q and n is even and at B+1 otherwise. Its length is B+Q+2 for the ordinary word at even n, B+Q for the other symmetric even cases or the ordinary odd case, B+Q−1 if exactly one of p,q is 1, and B+Q−2 otherwise.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent raw-substitution checker tests every possible starting position for 8,683 differences over 37 parameter triples, and verifies attainment at the stated endpoint. The Lean proof uses direct fixed-point and arithmetic-progression definitions.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/morse-word-progressions"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
