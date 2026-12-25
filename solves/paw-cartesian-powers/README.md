# A four-vertex counterexample to the local-global conjecture for induced edges

**Counterexample** · Verified 2026-12-25 · LuminaBench

Take a triangle with one extra vertex attached to a corner. Its vertices can be ordered so that the first k always induce as many edges as possible for their size. The same holds for its Cartesian square. In its cube, no optimal set of 50 vertices lies inside an optimal set of 52. Thus checking the first two powers cannot certify all higher powers.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Nikola Kuzmanovski in [Towards a Complete Local-Global Principle](https://arxiv.org/abs/2401.08299v1) (Conjecture 3.3, p. 5 of the preprint, attributed to Harper (2004). Conjecture 4.3, p. 835 of the journal article, Order 42 (2025).).

## Exact statement

For the paw graph P with edges 01, 02, 12 and 03, P and its Cartesian square have nested solutions to the induced edges problem. Its Cartesian cube has no nested solution. This refutes Kuzmanovski’s Conjecture 3.3 (journal Conjecture 4.3), the powers version of Harper’s question. The witness is irregular and the objective is induced-edge maximization.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean derives the layer identity, verifies both complete optimal chains, and rules out every optimal inclusion at sizes 50 and 52. Independent enumeration covers all 65,536 subsets of the square and 1,135 feasible labelled cube row counts. Lowering the edge threshold by one invalidates the test.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/paw-cartesian-powers"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.3-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
