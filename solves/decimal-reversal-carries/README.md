# Decimal reversal can preserve a product with carries

**Disproof** · Verified 2026-12-03 · LuminaBench

Two numbers can each change when read backwards, and their reversed forms can multiply to the reversed product even when the multiplication has carries. The paper gives infinitely many examples with the second factor fixed at 858,088.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ezerman, Martianus Frederic, Meyer, Bertrand, and Sole, Patrick in [On Polynomial Pairs of Integers](https://arxiv.org/abs/1210.7593v2) (JIS 18 (2015), Article 15.3.5, Table 1 and Conjecture 4, p. 5.).

## Exact statement

There are arbitrarily large A with B = 858088 such that A and B are both nonpalindromes, R(AB) = R(A)R(B), and the product of their decimal digit polynomials differs from the digit polynomial of AB.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Lean proof separates three blocks, reverses the product, and compares the constant coefficients of rational digit polynomials. The independent checker tests 161 formal-family parameters and 791 two-gap variants.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/decimal-reversal-carries"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
