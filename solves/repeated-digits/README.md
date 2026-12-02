# Repeated digits in vertical cancellable fractions

**Counterexample** · Verified 2026-12-02 · LuminaBench

Duplicating the canceled digit gives two valid deletions in the new fraction. Counting those duplicates disproves the proposed asymptotic uniqueness for every nonzero digit.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Mohsen Aliabadi in [The exponential rarity of vertical cancellable fractions](https://combinatorialpress.com/article/jcmcc/Volume%20131/the-exponential-rarity-of-vertical-cancellable-fractions.pdf) (Conjecture 5.1, printed page 510).

## Exact statement

For each nonzero decimal digit, the number of marked cancellations on multiply cancellable pairs fails to be little-o of all marked vertical cancellations.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean proves the injection and the growth contradiction. A separate exact checker reproduces both counts through five digits and checks 3,464 images and both of their marked positions.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/repeated-digits"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
