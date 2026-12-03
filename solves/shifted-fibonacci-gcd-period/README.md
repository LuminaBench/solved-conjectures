# The least period of the shifted Fibonacci gcd

**Proof** · Verified 2026-12-03 · LuminaBench

Add the same integer to consecutive Fibonacci numbers and take their greatest common divisor. For every shift of absolute value at least two, a finite divisor test gives the exact number of steps before the pattern repeats. Shifts +10 and −10 give periods 120 and 24.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Annalena Rahn and Martin Kreh in [Greatest Common Divisors of Shifted Fibonacci Sequences Revisited](https://cs.uwaterloo.ca/journals/JIS/VOL21/Kreh/kreh6.pdf) (Journal of Integer Sequences 21 (2018), Article 18.6.7, p. 11, Problem 13; definitions on pp. 1 and 3.).

## Exact statement

For each integer a with |a| ≥ 2, take all divisors d of a⁴−1. If z is the first positive zero index of F modulo d and c = F(z+1) modulo d, retain d when −a is a power of c. The least period of gcd(F(n)+a,F(n+1)+a) on all integer indices is the least common multiple of z times the multiplicative order of c over the retained divisors.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves that the formula is positive and divides exactly the periods. An independent checker treats 74 signed shifts, checks 159,664 whole-cycle terms and compares 13,524 literal signed-index gcds.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/shifted-fibonacci-gcd-period"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
