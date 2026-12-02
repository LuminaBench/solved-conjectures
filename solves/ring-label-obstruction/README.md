# A zero-divisor graph with too many universal vertices for a prime labeling

**Proof** · Verified 2026-12-02 · LuminaBench

A 32-element commutative ring produces a graph with seven vertices adjacent to all the others. Only three labels can serve those vertices, which rules out a prime labeling and answers Fox and Mooney’s existence question.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by N. Bradley Fox and Christopher P. Mooney in [On prime labelings of zero-divisor graphs](https://combinatorialpress.com/article/cn/volume%20236/on-prime-labelings-of-zero-divisor-graphs.pdf) (Question 4.5, printed page 98).

## Exact statement

A finite commutative ring has a 15-vertex zero-divisor graph that has a triangle and a missing edge and admits no prime labeling. The ring consists of triples modulo eight with a common residue modulo four.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks all 15 vertices, counts seven universal vertices and three possible labels and proves the resulting obstruction. An independent exact checker works in idealization coordinates, verifies the embedding on all 1,024 input pairs and rules out every choice of eight labels for a clique.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/ring-label-obstruction"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
