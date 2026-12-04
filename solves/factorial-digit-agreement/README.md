# Digit agreement for the trailing zeros of (b^k)!

**Proof** · Verified 2026-12-04 · LuminaBench

In every base, count the trailing zeros of the factorial of a power of that base. Compare the count with the same number of leading digits from its limiting slope. Agreement can fail only among the last one plus the number of digits of the exponent. A base-fifteen example needs that extra digit.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Antonio M. Oller-Marcén and José María Grau in [On the Base-b Expansion of the Number of Trailing Zeros of b^k!](https://arxiv.org/abs/1002.4175v1) (Conjecture 1, arXiv:1002.4175v1, p. 12. The journal version, JIS 14 (2011), Article 11.6.8, labels the statement Conjecture 23 on p. 15 and specifies the decimal truncation convention on p. 4.).

## Exact statement

For every base b ≥ 2 and exponent k ≥ 1, the base-b digits of Z_b(b^k) and the first k digits of the infinite expansion of ϑ(b) differ at no more positions than the number of base-b digits of k plus one.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent checker computes factorial valuations by repeated quotients, obtains the target digits by long division, and compares 7,536 parameter pairs. It also computes 205 factorials literally, checks the printed decimal data and verifies the sharp base-fifteen example.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/factorial-digit-agreement"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
