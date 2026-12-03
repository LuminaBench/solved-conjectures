# Prime supports determine optimal coprime labelings of balanced complete bipartite graphs

**Proof** · Verified 2026-12-03 · LuminaBench

For every balanced complete bipartite graph, an optimal coprime labeling can be built from a finite set of primes. Use the smallest eligible products on one side and the smallest positive common coprimes on the other.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Berliner, Adam H., Dean, Nathaniel, Hook, Jonelle, Marr, Alison, Mbirika, Aba, and McBee, Cayla D. in [Coprime and Prime Labelings of Graphs](https://arxiv.org/abs/1604.07698v2) (JIS 19 (2016), Article 16.5.8, Definition 13 and Conjecture 14, p. 9.).

## Exact statement

For each positive n there is a finite prime set P whose first n smooth numbers greater than one and their first n positive common coprime labels realize the minimum coprime labeling of the complete bipartite graph K(n,n).

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof compresses both parts of an optimal vertex labeling. The exact checker verifies 16 minima and their predecessor obstructions against OEIS A213273, with independent vertex enumeration through n = 6.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/prime-support-bipartite"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
