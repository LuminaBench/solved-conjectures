# Annihilator sizes and degrees in an endomorphism graph

**Counterexample** · Verified 2026-12-02 · LuminaBench

The proposed maximum degree is 160. Translation by the identity proves that at most 80 maps can annihilate a nonzero endomorphism. The largest number of outgoing neighbors is 78.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Vijay Kumar Bhat, Pradeep Singh, and Shriya Negi in [Zero divisor graph of endomorphism ring of direct product of groups](https://combinatorialpress.com/article/um/volume%20125/zero-divisor-graph-of-endomorphism-ring-of-direct-product-of-groups.pdf) (Conjecture 2.4, printed page 99).

## Exact statement

In the endomorphism ring of the product of cyclic groups of orders two and twenty, every nonzero matrix has at most 80 right annihilators, contradicting the proposed maximum degree of 160.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the translation bound and a sharp raw example. A separate checker computes images and kernels as actual sets and tests 570,592 compositions across seven rings.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/endomorphism-degrees"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
