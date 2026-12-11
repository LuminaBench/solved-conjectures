# A rotation proof of the fractional digit runs in canonical silver-mean expansions

**Proof** · Verified 2026-12-11 · LuminaBench

Write the positive integers in canonical base 1+√2. In the first fractional column the only stretches of nonzero digits are 11 and 2211. In the second they are six ones, or six ones followed by six twos. We prove the pattern for every fractional place and explain why the order reverses from one column to the next. Each allowed pattern appears infinitely often.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Michel Dekking and Ad van Loon in [On the representation of the natural numbers by powers of the golden mean](https://arxiv.org/abs/2111.07544v1) (Negative-column conjecture at the end of Section 7.3, arXiv:2111.07544v1, p. 12. The expansion conventions and examples are on p. 11. Retained in The Fibonacci Quarterly 61 (May 2023), p. 117, doi:10.1080/00150517.2023.12427407.).

## Exact statement

Let L₀=L₁=2 and Lⱼ₊₂=2Lⱼ₊₁+Lⱼ. For every j ≥ 1, each maximal nonzero block in column −j is Lⱼ ones alone, or Lⱼ ones and Lⱼ twos with the twos last for even j and first for odd j. Both patterns recur arbitrarily far out for every j. This holds for every choice of canonical representative.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies existence, complete coverage with zeros on both sides, and unbounded recurrence of each form. An independent exact program checks 12,495 blocks in the first ten negative columns through N=50,000, plus 1,274 boundary digits in distant examples through column −64.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/dekking-van-loon-silver-negative-runs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
