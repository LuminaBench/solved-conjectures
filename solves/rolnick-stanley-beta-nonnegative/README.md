# The secondary coefficient of a regular Stanley sequence

**Proof** · Verified 2026-12-05 · LuminaBench

A Stanley sequence repeatedly adds the smallest number that avoids a three-term arithmetic progression. Rolnick showed that the starts of the blocks in a regular sequence grow as a sum of two exponential terms. The smaller term always has a nonnegative coefficient: a negative coefficient would eventually force three equally spaced entries.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Rolnick in [On the classification of Stanley sequences](https://arxiv.org/abs/1408.1940v1) (Conjecture 2.8, European Journal of Combinatorics 59 (2017), 51–70; first posted in August 2014.).

## Exact statement

For every regular Stanley sequence S(A), the secondary coefficient β(A) in the eventual block-start formula is nonnegative, resolving Rolnick’s Conjecture 2.8.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent greedy construction tests 11 different cores and verifies 54 explicit arithmetic progressions that a hypothetical negative coefficient would force.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/rolnick-stanley-beta-nonnegative"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
