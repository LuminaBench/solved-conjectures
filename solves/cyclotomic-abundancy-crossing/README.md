# Two cyclotomic abundancy crossings

**Proof** · Verified 2026-12-02 · LuminaBench

For the sixth cyclotomic polynomial, the prime-factor product of its odd part is less than two at both 5 and 17. Including the argument prime raises the product strictly above two in both cases.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Joshua Zelinsky in [The sum of the reciprocals of the prime divisors of an odd perfect or odd primitive non-deficient number](https://arxiv.org/abs/2402.14234v5) (Question 26 on physical p. 18 of arXiv:2402.14234v5, and Question 2 on p. 17 of INTEGERS 25 (2025), A59. Proposition 24 on arXiv p. 17 gives the linear control.).

## Exact statement

For the sixth cyclotomic polynomial, the prime-factor product of its odd part is less than two at both 5 and 17. Including the argument prime raises the product strictly above two in both cases.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker reconstructed cyclotomic values by the divisor-product identity, factored 226 eligible odd parts exactly, and verified both strictly crossing rational pairs.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cyclotomic-abundancy-crossing"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
