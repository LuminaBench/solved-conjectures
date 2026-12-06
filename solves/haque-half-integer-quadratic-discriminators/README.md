# Three short prefixes exclude the powers-of-three discriminator for half-integer quadratics

**Proof** · Verified 2026-12-06 · LuminaBench

For a quadratic sequence with odd half-integer coefficient numerators, the smallest modulus separating the first n terms cannot always be the next power of three. A failure already occurs among the first two, three or four terms. In the family singled out by Haque, failures also occur at infinitely many larger prefixes.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Sajed Haque in [Quadratic sequences with prime power discriminators](https://arxiv.org/abs/2209.03265v2) (Conjecture 25 of §5.3, arXiv:2209.03265v2 (2022), pp. 20–21. First stated as Conjecture 72 in §5.4.3 of the 2017 Waterloo thesis, p. 74.).

## Exact statement

For every half-integer quadratic in the domain of Haque’s Conjecture 25, some positive prefix length fails the powers-of-three discriminator law. The conclusion holds for every quadratic with odd numerator coefficients and every integer constant.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker computes least moduli directly for 6,912 signed coefficient and shift triples, verifies 6,912 larger systematic prefix obstructions and checks Sun’s translated integer-coefficient example through 89 prefix lengths.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/haque-half-integer-quadratic-discriminators"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
