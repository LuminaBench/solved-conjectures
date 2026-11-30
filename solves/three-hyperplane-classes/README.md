# All three classes of long hyperplanes occur in a boolean representation

**Proof** · Verified 2026-11-30 · LuminaBench

An eight-point complex of dimension three realizes all classes. Eleven maximal long hyperplanes divide into classes of sizes one, one and nine.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original question by Stuart Margolis, John Rhodes, and Pedro V. Silva in [Topics in Boolean Representable Simplicial Complexes](https://arxiv.org/abs/2309.07676v1) (Problem 5.4, partition (6), and Example 5.3 on physical p. 12; definitions on pp. 3 and 11).

## Exact statement

Can the three classes of maximal long hyperplanes from partition (6) all occur for a boolean-representable paving complex?

Lean declaration in `_root_`

```lean
∃ (n d R K B M F : ℕ) (rows : ℕ → ℕ), 0 < n ∧ 2 ≤ d ∧
    let points := List.range n
    let masks := List.range (2^n)
    let top := 2^n-1
    let inside := fun (s t : ℕ) => s &&& t == s
    let size := fun (s : ℕ) => (points.filter (fun i => s.testBit i)).length
    let repr := masks.filter (fun t => R.testBit t)
    let H := rows top
    let maximal := masks.filter (fun t => M.testBit t)
    let meets := fun t => maximal.any (fun u => u != t && decide (d ≤ size (t &&& u)))
    R.testBit 0 = true ∧ R.testBit top = true ∧
    repr.all (fun t => repr.all (fun u => R.testBit (t &&& u))) = true ∧
    repr.all (fun t => masks.all (fun s => (rows t).testBit s ==
      (s == 0 || (inside s t && points.any (fun i => s.testBit i &&
        repr.any (fun u => inside u t && !u.testBit i &&
          (rows u).testBit (s ^^^ 2^i))))))) = true ∧
    masks.all (fun s => (decide (d < size s) || H.testBit s) &&
      (!H.testBit s || decide (size s ≤ d+1))) = true ∧
    masks.any (fun s => H.testBit s && size s == d+1) = true ∧
    masks.all (fun s => K.testBit s == (H.testBit s &&
      points.all (fun i => s.testBit i || !H.testBit (s ||| 2^i)))) = true ∧
    masks.all (fun t => B.testBit t == (decide (d+1 ≤ size t) &&
      masks.all (fun s => !K.testBit s || !inside s t))) = true ∧
    masks.all (fun t => M.testBit t == (B.testBit t &&
      masks.all (fun u => !B.testBit u || u == t || !inside t u))) = true ∧
    masks.all (fun t => F.testBit t == masks.all (fun s => !H.testBit s || !inside s t ||
      points.all (fun i => t.testBit i || H.testBit (s ||| 2^i)))) = true ∧
    maximal.any (fun t => F.testBit t && !meets t) = true ∧
    maximal.any (fun t => !F.testBit t && !meets t) = true ∧
    maximal.any (fun t => !F.testBit t && meets t) = true
```

## Verification

claude-opus-5-5-high passed the statement-fidelity audit. Lean 4.33.1 accepted the proof with zero warnings using Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```text
'result' depends on axioms: [propext]
```

Lean checks all 256 subsets and the representing Moore-family chain recursion. The independent checker regenerates faces directly from their four-point description. The accompanying paper also gives a separate mathematical argument for dimension two.

[Read the complete four-gate transcript](verification.txt).

## Reproduce

From the repository root with a matching Lean project available, run

```sh
entry="$PWD/solves/three-hyperplane-classes"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver gpt-6.2-astra. Referee claude-opus-5-5-high. [Return to the catalog](../../README.md).
