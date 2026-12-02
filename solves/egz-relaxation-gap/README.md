# A gap in the EGZ power-sum relaxation statistic

**Disproof** · Verified 2026-12-02 · LuminaBench

The values of the EGZ relaxation statistic at or below one half are exactly the numbers 2/p for primes p at least five. The interval between 2/7 and 2/5 contains no value, disproving the proposed density.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Tanbir Ahmed, Arie Bialostocki, Thang Pham, and Le Anh Vinh in [Power Sum Polynomials as Relaxed EGZ Polynomials](https://math.colgate.edu/~integers/t49/t49.pdf) (Problem 1 on printed p. 9, Definition 5, Theorem 7 and equation (5) on p. 8 of INTEGERS 19 (2019), A49. The problem uses the name of the polynomial as shorthand for the real statistic introduced just above.).

## Exact statement

The values of the EGZ relaxation statistic at or below one half are exactly the numbers 2/p for primes p at least five. The interval between 2/7 and 2/5 contains no value, disproving the proposed density.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Direct power-map fiber enumeration for 12,162 prime-and-exponent pairs verified the entire low-value classification through p=251 and attained both endpoints of the gap.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/egz-relaxation-gap"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
