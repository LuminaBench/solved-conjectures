# Losing positions in three-pile Nim with a threshold pass

**Proof** · Verified 2026-12-02 · LuminaBench

A single shared pass changes the losing xor from zero to one exactly when the pass is available and the pile total reaches a positive multiple-of-four threshold.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ryohei Miyadera and Hikaru Manabe in [Restricted Nim with a Pass](https://math.colgate.edu/~integers/xg3/xg3.pdf) (Conjecture 1 and Definition 4.1, printed and physical page 15 of INTEGERS 23 (2023), G3. The journal added this section after the 2022 arXiv version.).

## Exact statement

For every positive threshold divisible by four, the full set of losing positions is the three-part set in Conjecture 1.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent retrograde enumeration checks 164,616 game states and six thresholds outside the claim.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/threshold-nim-pass"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
