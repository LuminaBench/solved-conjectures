# The Apéry spectrum of {0, a, b, kb} at its largest generator

**Family Theorem** · Verified 2026-11-26 · LuminaBench

Two floor calculations locate the attainable positions in each block and give the full spectrum, including repeated values.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Prashant Chaudhary and Kapil Khandelwal in [Undershoot of h-fold sumsets: Apéry spectra, similar ordering and the three-distance theorem](https://arxiv.org/abs/2611.33046v1) (§8, Open Problems, item 2).

## Exact statement

Let $0<a<b$ be coprime integers, let $k\geq3$, and set $d=kb$. At modulus $d$, the Apéry spectrum of $\{0,a,b,d\}$ is the decreasing rearrangement of the gap masses in Theorem 1 of the [paper](paper.pdf), followed by zeros. Two signed integer floors determine the occupied prefix in each reflected block of width $b$. The formula preserves every multiplicity.

There are exactly $b+k-3$ positive entries. The largest is

$$
\binom{d-b}{2}+\binom{b-a}{2}+\binom{a}{2}.
$$

Equivalently, the original infinite spectrum is precisely the sequence returned by indexing the finite list computed by the formula, with a default value of zero at every index past its end.

Lean declaration in `AperyRectangle`

```lean
theorem padded_spectrum {a b k : ℕ} (ha : 0 < a) (hab : a < b)
    (hc : a.Coprime b) (hk : 3 ≤ k) (f : ℕ → ℕ) :
    PaperSpectrum a b k f ↔ ∀ n, f n = ((floorSpectrum a b k)[n]?).getD 0
```

<picture><source media="(prefers-color-scheme: dark)" srcset="../../assets/figures/apery-spectrum-kb-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../assets/figures/apery-spectrum-kb-light.svg"><img src="../../assets/figures/apery-spectrum-kb-light.svg" alt="For {0, 2, 5, 15}, both coefficient streams contribute a 2. The five positive entries are followed by zeros." width="100%"></picture>

For {0, 2, 5, 15}, both coefficient streams contribute a 2. The five positive entries are followed by zeros.

## Verification

Gemini 4 Neon passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'AperyRectangle.padded_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Four independent calculations agree on 1,390 parameter triples. The authors’ reference program also matches the compiled Lean function on all 22,968 positive entries of the 1,251 in-domain triples in the primary grid.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/apery-spectrum-kb"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Discovery, formalization and audit by GPT-6.2 Astra and Gemini 4 Neon. [Return to the catalog](../../README.md).
