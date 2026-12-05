# A prime-power congruence for Tutte evaluations of complete graphs

**Proof** · Verified 2026-12-05 · LuminaBench

For complete graphs, Mani and Stones predicted exactly how a Tutte-polynomial evaluation changes when the number of vertices drops by the totient of an odd prime power. The proof gives the predicted congruence for every pair of integer evaluation parameters in Conjecture 1, including its exceptional first graph order.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Arun P. Mani and Rebecca J. Stones in [The Number of Labeled Connected Graphs Modulo Prime Powers](https://nbjl.nankai.edu.cn/_upload/article/files/b8/df/788a01c9442a8597ae8379cb37f1/85ba6a83-80bd-493a-8a14-4ad8a6fb3686.pdf) (SIAM Journal on Discrete Mathematics 30 (2016), section 4, Conjecture 1, printed page 1055.).

## Exact statement

For odd prime p, k≥1, n≥p^k, integers a,b with b≢1 (mod p), the complete-graph Tutte value T_n(a,b) is congruent modulo p^k to b^{φ(p)/2}−1 when n=p and a≡1 (mod p), and to b^{φ(p^k)/2}T_{n−φ(p^k)}(a,b) otherwise.

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The checker compares 25 spanning-subgraph expansions with independent sums over pinned vertex colorings. It checks 2,404 instances of the printed congruence and all 54 possibilities at modulus nine and order nine.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/mani-stones-tutte-prime-power-congruence"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
