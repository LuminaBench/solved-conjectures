# A shift-invariant discriminator with quadratic growth

**Counterexample** · Verified 2026-12-06 · LuminaBench

For a sequence of distinct integers, its discriminator is the smallest positive modulus that gives different remainders for all entries in a window. Here that modulus is exactly the same for every starting position and grows quadratically with window length.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Sajed Haque and Jeffrey Shallit in [A class of exponential sequences with shift-invariant discriminators](https://arxiv.org/abs/1702.00802v1) (Two unnumbered final questions in Section 5 of The Fibonacci Quarterly 57 (2019), p. 8. Both questions also occur in the 2017 preprint.).

## Exact statement

There exists an integer sequence with distinct terms whose discriminator is independent of the starting index and exceeds every linear upper bound at arbitrarily large window lengths.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker searches every positive modulus up to the predicted minimum for 4,192 shifted windows in each of two weight constructions. It rejects altered weights and distinguishes the earlier prefix-only construction.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/haque-shallit-shift-discriminator"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
