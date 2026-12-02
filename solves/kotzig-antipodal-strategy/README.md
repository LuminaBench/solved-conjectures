# An antipodal strategy in Kotzig’s Nim

**Proof** · Verified 2026-12-02 · LuminaBench

On a circle of 2a vertices, the player to move first in Kotzig’s Nim can always win whenever the legal step set includes a. The player opens with the half-turn and answers every move with another half-turn. This settles Conjecture 4.13 for every positive second step.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Xin Lu Tan and Mark Daniel Ward in [On Kotzig's Nim](https://math.colgate.edu/~integers/og6/og6.pdf) (Conjecture 4.13 and Remark 4.14, printed and physical p. 25 of INTEGERS 14 (2014), G6. Page 2 fixes the initial mark at zero. Page 6 gives the in-domain control Γ(1,4;2) ∈ N.).

## Exact statement

On a circle of 2a vertices, the player to move first in Kotzig’s Nim can always win whenever the legal step set includes a. The player opens with the half-turn and answers every move with another half-turn. This settles Conjecture 4.13 for every positive second step.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker solves all 255 two-step instances with 1≤a≤15 and 1≤b≤2a+1 by direct evaluation of the finite legal histories. An independent strategy traversal checks 3,455 reply states, including 125 move sets with two additional distinct steps. It reproduces the published outcomes for Γ(1,4;2) and Γ(1,2;7).

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/kotzig-antipodal-strategy"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
