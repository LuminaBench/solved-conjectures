# Optimal cube lengths in symmetric distinct DNF tautologies

**Proof** · Verified 2026-12-02 · LuminaBench

For 2 ≤ u ≤ n, the greatest attainable minimum cube length of a distinct-support DNF tautology on n variables whose cubes have length at most u is min(u−1, floor(n/2)), under invariance by either the symmetric or alternating group.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Manuel Kauers, Martina Seidl, and Doron Zeilberger in [On the maximal minimal cube lengths in distinct DNF tautologies](https://arxiv.org/abs/1902.03431v1) (ArXiv v1 physical p. 3, final paragraph after Table 4. The same formula is numbered Conjecture 3.1 on printed p. 50 (physical p. 4) of Discrete Mathematics Letters 2 (2019), pp. 47–51.).

## Exact statement

For 2 ≤ u ≤ n, the greatest attainable minimum cube length of a distinct-support DNF tautology on n variables whose cubes have length at most u is min(u−1, floor(n/2)), under invariance by either the symmetric or alternating group.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact evaluation of 59,094 compatible signed-cube orbit families across 72 combinations of group, variable count and cap, for 2 ≤ u ≤ n ≤ 9.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/symmetric-dnf-cube-length"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
