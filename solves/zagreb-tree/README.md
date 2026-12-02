# A tree exceeding the proposed second Zagreb connection maximum

**Counterexample** · Verified 2026-12-02 · LuminaBench

Moving one leaf between two hubs gives a 17-vertex tree with matching number six. Its second Zagreb connection index is 612, above all three proposed extremizers.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Xia Wang, Lingping Zhong, and Guoqing Ding in [On maximum Zagreb connection indices for trees with fixed matching number](https://combinatorialpress.com/article/ars/volume%20164/on-maximum-zagreb-connection-indices-for-trees-with-fixed-matching-number.pdf) (Conjecture 3.1, printed page 128).

## Exact statement

The three conjectured tree shapes do not always maximize the second Zagreb connection index for a fixed order and matching number.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the distance-two index and matching and vertex-cover certificates. Independent breadth-first distances and exhaustive matching enumeration yield 612 for the witness and 600, 608 and 608 for the candidates.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/zagreb-tree"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
