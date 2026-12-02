# Incoming arcs in four arithmetic graphs

**Proof** · Verified 2026-12-02 · LuminaBench

For each positive target, infinitely many integers have an incoming arc for the digit sum and both prime-factor counts. The divisor count has the same property exactly for targets greater than one. Each of the four graphs omits infinitely many potential incoming neighbors.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam in [Directed graphs of integers with arcs determined by an arithmetic function](https://arxiv.org/abs/2303.13017) (Question 5 in Section 3 of the preprint, Question 3.5 in the 2025 journal article.).

## Exact statement

In the digit-sum, divisor-count and prime-factor-count graphs, classify the targets having infinitely many incoming neighbors, and the targets having only finitely many missing neighbors.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

241 exact digit automata, 680 factor-count comparisons; unique divisor-count-one witness through 499.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/incoming-arcs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
