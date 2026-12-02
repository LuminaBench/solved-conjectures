# Counting equal-type involution factorizations

**Counterexample** · Verified 2026-12-02 · LuminaBench

Two involutions with eight fixed points each can produce a specified involution of the same type in 1,725,990 ways. The conjectured expression gives 1,724,520. A cycle decomposition gives the corrected formula.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Omar Tout, Alain Goupil, and Ibrahim Al-Ayyoub in [Explicit expression for the product of the classes of fixed-point free involutions](https://www.dmlett.com/archive/v16/DML25_v16_pp100-107.pdf) (Conjecture 4.1, equation (14), page 107 (physical page 8). Class coefficient equations (4) and (5) on page 101 and Example 3.5 on page 107.).

## Exact statement

Two involutions with eight fixed points each can produce a specified involution of the same type in 1,725,990 ways. The conjectured expression gives 1,724,520. A cycle decomposition gives the corrected formula.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Quot.sound]
```

Frobenius character arithmetic and explicit labeled involution enumeration. The latter checks 44 parameter pairs and a printed coefficient.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/involution-class-coefficient"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
