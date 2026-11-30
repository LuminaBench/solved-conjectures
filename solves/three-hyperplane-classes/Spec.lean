import Mathlib.Data.Nat.Bitwise
set_option autoImplicit false

#check (show Prop from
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
    maximal.any (fun t => !F.testBit t && meets t) = true)
