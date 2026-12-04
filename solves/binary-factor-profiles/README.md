# A subexponential bound for binary factor-complexity profiles

**Disproof** · Verified 2026-12-04 · LuminaBench

For each binary word, count how many different blocks it contains at each length. The number of different count sequences grows subexponentially with word length. This refutes Enayati and Green’s predicted exponential growth.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Hannah Vogel in [On the shape of subword complexity sequences of finite words](https://arxiv.org/abs/1309.3441v2) (Conjecture 7.1 (Enayati and Green), p. 26; Definition 7.1 and Example 3.1.).

## Exact statement

If a₂(n) counts the distinct contiguous-factor profiles of length-n binary words, then a₂(n) is not asymptotic to 2^(n/2). The finite bound a₂(n) ≤ (n+2)^(3M+2) holds whenever M > 0 and M² ≥ (n+1) floor(log₂(n+1)).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A direct factor-set enumeration and a separate suffix-array endpoint calculation reproduce the published counts. A minority-position decoder independently reconstructs every higher count at every tested cutoff.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/binary-factor-profiles"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
