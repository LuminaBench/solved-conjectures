# A dependent Stanley sequence with no deletable elements

**Counterexample** · Verified 2026-12-05 · LuminaBench

Rolnick conjectured that every dependent Stanley sequence contains infinitely many terms that can be deleted. In the example proved here, deleting even one term leaves arbitrarily large gaps that the greedy rule would have to fill. This holds for every term, including all fifteen terms of the initial block.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Rolnick in [On the classification of Stanley sequences](https://arxiv.org/abs/1408.1940v1) (Conjecture 4.3, §4.1, European Journal of Combinatorics 59 (2017), 51–70. Conjecture 4.7 on p. 24 of arXiv:1408.1940v1 (2014).).

## Exact statement

There is a dependent Stanley sequence with no deletable terms. For every one-term deletion, the resulting sequence fails the greedy rule after every finite seed.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent checker reconstructs the greedy sequence and its core through 10,000 and enumerates all covering pairs at 3,447 witnesses over nine ternary scales. The Lean proof treats every index and every possible finite seed.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/rolnick-stanley-indispensable-elements"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
