# Prescribed palindromic periods for greedy continued fractions

**Proof** · Verified 2026-12-05 · LuminaBench

For every rational numerator at least one, every positive even length occurs as the shortest repeating block of digits for infinitely many square roots. For integer numerators, every positive odd length occurs as well. The interior of each block reads the same forwards and backwards.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by John Greene and Jesse Schmieg in [Continued Fractions with Non-Integer Numerators](https://cs.uwaterloo.ca/journals/JIS/VOL20/Greene/greene3.pdf) (Conjecture 37, Journal of Integer Sequences 20 (2017), Article 17.1.2, p. 23.).

## Exact statement

Both parts of Greene and Schmieg’s Conjecture 37 hold for the greedy expansion of square roots of nonsquare positive integers. The final digit of each period is twice the initial digit.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent exact quadratic-irrational checker computes the greedy digits and their least period on 4,968 constructed inputs. It also reproduces the source’s worked example with numerator 12 and radicand 7.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/prescribed-palindromic-periods"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
