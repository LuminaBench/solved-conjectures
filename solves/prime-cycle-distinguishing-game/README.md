# Two colors suffice in the distinguishing game on prime cycles

**Proof** · Verified 2026-12-05 · LuminaBench

Two players take turns coloring the vertices of a cycle. When its length is a prime of at least eleven, the first player can use just two colors to break every rotation and reflection, whatever the second player does.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Sylvain Gravier, Kahina Meslem, Simon Schmidt, and Souad Slimani in [A New Game Invariant of Graphs: the Game Distinguishing Number](https://arxiv.org/abs/1410.3359v7) (Gravier, Meslem, Schmidt and Slimani, DMTCS 19(1), Article 2 (2017), Conjecture 6.2, p. 14.).

## Exact statement

For every prime p ≥ 11, the Gentle-first game distinguishing number of the cycle Cₚ is exactly 2.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independent checker enumerates 52,064 terminal colorings across seven small prime cycles, checks 23 intermediate prime sum-covers, and verifies the modulus-37 construction used for all larger primes.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/prime-cycle-distinguishing-game"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
