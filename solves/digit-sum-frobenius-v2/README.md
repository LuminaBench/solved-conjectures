# The largest missing digit sum of a multiple

**Proof** · Verified 2026-12-02 · LuminaBench

A finite calculation finds the largest digit sum missing from the multiples of a given number. For the bases and moduli in the question, every weight from n−1 onward occurs, and infinitely many moduli attain the sharp bound n−2.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam in [Directed graphs of integers with arcs determined by an arithmetic function](https://arxiv.org/abs/2303.13017) (Question 4 in Section 3 of the preprint and Question 3.4 of the journal article.).

## Exact statement

Let b ≥ 2 and n ≥ 1 with gcd(n,b−1) = 1 and a prime factor of n not dividing b. Form P = {bⁱ mod n : 0 ≤ i < n}. Start at S₀ = {0} and put Sᵤ₊₁ = Sᵤ + P modulo n. The Frobenius number is the largest positive u ≤ n−2 with 0 outside Sᵤ.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

660 base/modulus pairs, 60,460 positive weights, 351 exact nonempty coprime gap sets, 75 sharp odd moduli and a rejected shortened cutoff.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/digit-sum-frobenius-v2"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
