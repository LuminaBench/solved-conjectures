# A regular Stanley sequence missing a small member of its core

**Counterexample** · Verified 2026-12-05 · LuminaBench

Changing three entries in the first block produces a regular Stanley sequence whose independent core contains 3. The new sequence misses 3 even though the largest integer omitted by its core is 18. The construction gives examples with arbitrarily large character.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by David Rolnick in [On the classification of Stanley sequences](https://arxiv.org/abs/1408.1940v1) (Conjecture 2.11, p. 9, arXiv:1408.1940v1 (2014). The conjecture is absent from the 2017 journal edition.).

## Exact statement

Rolnick’s 2014 preprint Conjecture 2.11 fails. A regular Stanley sequence of character 19 and shift 1 lacks the core term 3 below the largest omitted integer 18.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent direct greedy enumeration through 10,000 checks both sequences, all 68 modular covers and 64 repair cases. Lean proves the greedy rules and block recurrences at every required index.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/rolnick-stanley-faithfulness"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
