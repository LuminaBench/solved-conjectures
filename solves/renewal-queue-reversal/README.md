# More variable service can reduce the mean wait in a two-server queue

**Counterexample** · Verified 2026-12-25 · LuminaBench

A queue with two servers can have a smaller average wait when jobs take either half a unit or one and a half units with equal chances than when every job takes one unit. The arrival law is the same in both systems and satisfies Whitt’s comparison with exponential gaps. Both waits are small. The guaranteed relative reduction is at least 20.25 percent.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Ward Whitt in [Comparison conjectures about the M/G/s queue](https://www.columbia.edu/~ww2040/comparisonConjectures1983.pdf) (Conjecture 1.3, printed page 204 (physical page 2). Model and stochastic orders on page 203.).

## Exact statement

Whitt’s Conjecture 1.3 fails for a stable first-come, first-served GI/G/2 queue. Gaps are 1/10 or 6 with probabilities 1/1000 and 999/1000. With service fixed at 1 the stationary mean wait is at least 1/1250000. With equally likely service times 1/2 and 3/2 it is at most 319/500000000. The proof establishes the strict reversal for finite means under the full convex-order hypotheses. The Poisson-input question is separate.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean verifies convex order for arbitrary convex tests, stationarity, convergence from the empty past and the strict comparison with both means finite. Exact independent propagation checks both service laws through 20 arrivals. A labelled-server simulation enumerates all histories through five arrivals. The robustness extension in the paper is analytical.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/renewal-queue-reversal"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
