# Reversing the order of sacrifices in cumulative subtraction games

**Disproof** · Verified 2026-12-05 · LuminaBench

In these take-away games both players choose less than the largest legal move. Their unique optimal choices cost the first player 2k and the second 3k for every integer k at least nine.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Gal Cohensius, Urban Larsson, Reshef Meir, and David Wahlstedt in [Cumulative subtraction games](https://arxiv.org/abs/1805.09368v3) (Conjecture 17 in arXiv:1805.09368v3, p. 21. Conjecture 37 in the journal edition, EJC 26 (2019), P4.52, p. 17.).

## Exact statement

There are infinitely many primitive five-action games with a unique optimal play in which Negative’s sacrifice exceeds Positive’s by an arbitrarily large amount.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

An independent minimax implementation recovers the published example, the four unique moves, and 37,620 value bounds across 99 parameters.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/cumulative-subtraction-sacrifices"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
