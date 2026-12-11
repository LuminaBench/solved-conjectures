# Vertical runs in the positive columns of canonical silver-mean expansions

**Proof** · Verified 2026-12-11 · LuminaBench

Write the positive integers one below another in base 1+√2, using the canonical rule. In any fixed column left of the units, every stretch between zeros has a prescribed number of ones followed by a prescribed number of twos. The lengths are consecutive Pell–Lucas numbers. We prove the rule in every positive column and show that these blocks recur arbitrarily far down the table. The ordinary convention already fails for 4, 5 and 6.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Michel Dekking and Ad van Loon in [On the representation of the natural numbers by powers of the golden mean](https://arxiv.org/abs/2111.07544v1) (Positive-column conjecture of Section 7.3, arXiv:2111.07544v1, p. 12, definitions and digit table on p. 11. Retained in The Fibonacci Quarterly 61 (May 2023), p. 117, doi:10.1080/00150517.2023.12427407.).

## Exact statement

Let L₀=L₁=2 and Lᵢ₊₂=2Lᵢ₊₁+Lᵢ. For each i>0 in the canonical silver-mean representations of N=1,2,…, every maximal nonzero block in column i consists of Lᵢ ones followed by Lᵢ₋₁ twos. Such blocks occur arbitrarily far out. Every positive integer admits a canonical expansion and the assertion holds for every choice of representative.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the universal statement and checks the ordinary counterexample. The exact checker compares canonical digits with Pell–Lucas ranks through N=50,000, checks 12,496 completed blocks in columns 1 through 11, and tests 1,440 endpoints through column 80.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/dekking-van-loon-silver-positive-runs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
