# A prime-square counterexample for the permanent of a Vandermonde matrix

**Counterexample** · Verified 2026-11-27 · LuminaBench

At n = 37, the permanent of the 36-by-36 matrix of powers leaves remainder 1110 on division by 1369.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Zhi-Wei Sun in [On permutations of {1,…,n} and related topics](https://arxiv.org/abs/1811.10503v6) (Conjecture 4.2(ii), Remark 4.2).

## Exact statement

Let $P(n)$ be the permanent of the matrix with entries $i^{j-1}$ for $1\le i,j<n$. Sun proposed that $n^2$ divides $P(n)$ whenever $n>1$, $n\not\equiv2\pmod4$ and $n\equiv1\pmod3$. The witness $n=37$ satisfies those hypotheses and gives $P(37)\equiv1110\pmod{1369}$.

Lean declaration in `_root_`

```lean
theorem result : ¬ (∀ n : ℕ, 1 < n → n % 4 ≠ 2 → n % 3 = 1 → n^2 ∣ f n)
```

## Verification

gemini-4-neon-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Independent exact-arithmetic programs compute 1110 modulo 1369 for the original permanent and 5 modulo 37 for the reduced Fourier minor. Full enumeration of 34,359,738,368 normalized sign vectors reproduces 1110.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/vandermonde-permanent"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee gemini-4-neon-high. [Return to the catalog](../../README.md).
