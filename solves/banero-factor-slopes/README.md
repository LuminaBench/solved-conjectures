# Equal-sum factors of two infinite words with the same slope

**Proof** · Verified 2026-12-03 · LuminaBench

Two integer sequences with the same long-run average have arbitrarily long stretches, starting at the same place in each sequence, on which their sums agree exactly. The stretches can start arbitrarily far out, and their lengths can be required to be multiples of any fixed positive integer.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Graham Banero in [On additive complexity of infinite words](https://arxiv.org/abs/1209.4691v1) (JIS 16 (2013), Article 13.1.5, p. 6, Lemma 7 and Problems 9–10. Preprint Section 2.2, Problems 1–2.).

## Exact statement

If two infinite words over finite integer alphabets have bounded additive complexity and equal limiting slopes, then for every K there are an aligned starting position i and a length n>K at which the two contiguous factors have equal sums. The proof also works for arbitrary integer sequences with a common limiting average.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies the synchronized interval theorem from raw integer letters and real prefix-average limits. The independent checker tests 22,580 ordered periodic pairs, 45,160 exact interval sums, and 200 strides for a pair with an unbounded prefix difference.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/banero-factor-slopes"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
