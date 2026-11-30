import Mathlib.Data.Nat.Bitwise
set_option autoImplicit false

#check (show Prop from
  ∃ (n r H E T : ℕ) (rows : ℕ → ℕ),
    let points := List.range n
    let masks := List.range (2^n)
    let inside := fun (s t : ℕ) => s &&& t == s
    let size := fun (s : ℕ) => (points.filter (fun i => s.testBit i)).length
    let mat := fun (M : ℕ) =>
      M.testBit 0 && points.all (fun i => M.testBit (2^i)) &&
      masks.all (fun s => !M.testBit s ||
        (points.all (fun i => !s.testBit i || M.testBit (s ^^^ 2^i)) &&
         masks.all (fun t => !M.testBit t || decide (size s ≤ size t) ||
           points.any (fun i => s.testBit i && !t.testBit i && M.testBit (t ||| 2^i)))))
    let flats := masks.filter (fun t => T.testBit t)
    let J := rows (2^n-1)
    mat H = true ∧ mat E = true ∧
    masks.any (fun s => H.testBit s && size s == r) = true ∧
    masks.all (fun s => H.testBit s == (E.testBit s && decide (size s ≤ r))) = true ∧
    masks.any (fun s => E.testBit s && decide (r < size s)) = true ∧
    masks.all (fun t => T.testBit t ==
      masks.all (fun s => !H.testBit s || !inside s t || decide (r ≤ size s) ||
        points.all (fun i => t.testBit i || H.testBit (s ||| 2^i)))) = true ∧
    flats.all (fun t => masks.all (fun s => (rows t).testBit s ==
      (s == 0 || (inside s t && points.any (fun i => s.testBit i &&
        flats.any (fun u => inside u t && !u.testBit i &&
          (rows u).testBit (s ^^^ 2^i))))))) = true ∧
    masks.all (fun s => !J.testBit s || decide (size s ≤ r+2)) = true ∧
    masks.any (fun s => J.testBit s && size s == r+2) = true ∧ mat J = false)

private def endpointRows : Array ℕ := #[
  1, 3, 5, 0, 17, 0, 0, 0,
  257, 0, 0, 1807, 4369, 0, 0, 0,
  65537, 0, 327685, 0, 0, 1245235, 0, 0,
  16843009, 0, 0, 0, 0, 0, 0, 0,
  4294967297, 12884901891, 0, 0, 0, 0, 90194313301, 0,
  1103806595329, 0, 0, 0, 0, 0, 0, 0,
  281479271743489, 0, 0, 0, 0, 0, 0, 0,
  72340172838076673, 0, 0, 0, 0, 0, 0, 1663824147079198719,
  18446744073709551617, 55340232221128654851, 92233720368547758085, 0, 313594649253062377489, 0, 0, 0,
  4740813226943354765569, 0, 0, 33333266541193159771919, 80593824858037031014673, 0, 0, 0,
  1208944266358702884323329, 0, 6044721331793514421616645, 0, 0, 22970531356625713507794995, 0, 0,
  310698676454186641271095553, 0, 0, 0, 0, 0, 0, 0,
  79228162532711081671548469249, 237684487598133245014645407747, 0, 0, 0, 0, 1663791414367524335819929157717, 0,
  20361637770906747989587956596993, 0, 0, 0, 0, 0, 0, 0,
  5192376087906286159508272029171713, 0, 0, 0, 0, 0, 0, 0,
  1334440654591915542993625911497130241, 0, 0, 0, 0, 0, 0, 30692138224828058345266133765130778623]

private def row (t : ℕ) : ℕ := endpointRows[t]?.getD 0

theorem result :
  ∃ (n r H E T : ℕ) (rows : ℕ → ℕ),
    let points := List.range n
    let masks := List.range (2^n)
    let inside := fun (s t : ℕ) => s &&& t == s
    let size := fun (s : ℕ) => (points.filter (fun i => s.testBit i)).length
    let mat := fun (M : ℕ) =>
      M.testBit 0 && points.all (fun i => M.testBit (2^i)) &&
      masks.all (fun s => !M.testBit s ||
        (points.all (fun i => !s.testBit i || M.testBit (s ^^^ 2^i)) &&
         masks.all (fun t => !M.testBit t || decide (size s ≤ size t) ||
           points.any (fun i => s.testBit i && !t.testBit i && M.testBit (t ||| 2^i)))))
    let flats := masks.filter (fun t => T.testBit t)
    let J := rows (2^n-1)
    mat H = true ∧ mat E = true ∧
    masks.any (fun s => H.testBit s && size s == r) = true ∧
    masks.all (fun s => H.testBit s == (E.testBit s && decide (size s ≤ r))) = true ∧
    masks.any (fun s => E.testBit s && decide (r < size s)) = true ∧
    masks.all (fun t => T.testBit t ==
      masks.all (fun s => !H.testBit s || !inside s t || decide (r ≤ size s) ||
        points.all (fun i => t.testBit i || H.testBit (s ||| 2^i)))) = true ∧
    flats.all (fun t => masks.all (fun s => (rows t).testBit s ==
      (s == 0 || (inside s t && points.any (fun i => s.testBit i &&
        flats.any (fun u => inside u t && !u.testBit i &&
          (rows u).testBit (s ^^^ 2^i))))))) = true ∧
    masks.all (fun s => !J.testBit s || decide (size s ≤ r+2)) = true ∧
    masks.any (fun s => J.testBit s && size s == r+2) = true ∧ mat J = false
:= by
  refine ⟨7, 3, 5214401853277568295361076032141311, 1449122317559909139797111370128783359, 171475629344163508297480668264991627543, row, ?_⟩
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

#print axioms result
