# A uniform failure of eventual monotonicity for Stern polynomials

**Counterexample** · Verified 2026-12-05 · LuminaBench

Ulas predicted that these polynomials would eventually increase along the entire real line for each fixed even parameter. At parameter 18, the value at −4/5 exceeds the value at −2/3 at every index n from 4 onward. This refutes the proposed threshold.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Maciej Ulas in [Strong arithmetic property of certain Stern polynomials](https://arxiv.org/abs/1909.10844v1) (Conjecture 4.2(1), p. 16 of arXiv:1909.10844v1 (2019). The explicit polynomial evaluation also appears in the proof of Theorem 2.3.).

## Exact statement

For k=18 and every n≥4, the Stern polynomial at Ulas’s original index takes a strictly larger value at −4/5 than at −2/3. This refutes the monotonicity clause of Conjecture 4.2(1).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent exact checker evaluates 1,649 original index pairs and verifies the rational bounds in the manuscript. Lean proves that the same two arguments reverse the order for all n≥4 at k=18.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ulas-stern-polynomial-monotonicity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
