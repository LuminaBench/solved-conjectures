# Bounded parity index characterizes powers of unbordered binary words

**Proof** · Verified 2026-12-03 · LuminaBench

Count binary words of each length that avoid a given pattern and subtract the odd-parity count from the even-parity count. These differences stay bounded only when the pattern consists of repetitions of a word with no nonempty proper prefix equal to a suffix.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Aleksandar Ilić, Sandi Klavžar, and Yoomi Rho in [Parity Index of Binary Words and Powers of Prime Words](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i3p44/pdf) (Electronic Journal of Combinatorics 19(3) (2012), P44, Conjecture 5 on p. 8).

## Exact statement

If the absolute parity index of a binary pattern is at most one in every positive dimension, the pattern is a positive power of an unbordered word. The argument allows any finite uniform bound.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the implication from literal even and odd counts of pattern-avoiding words. Independent automaton enumeration checks 4,094 patterns up to dimension 60, with direct enumeration for 1,260 pattern-dimension pairs.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/bounded-parity-words"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
