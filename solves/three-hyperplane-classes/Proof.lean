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

private def endpointRows : Array ℕ := #[
  1, 3, 5, 15, 17, 51, 85, 0,
  257, 771, 1285, 0, 4369, 0, 0, 32767,
  65537, 196611, 327685, 0, 1114129, 0, 0, 0,
  16843009, 0, 0, 0, 0, 0, 0, 0,
  4294967297, 12884901891, 21474836485, 0, 73014444049, 0, 0, 0,
  1103806595329, 0, 0, 0, 18764712120593, 0, 0, 0,
  281479271743489, 0, 0, 0, 0, 0, 0, 0,
  72340172838076673, 0, 0, 0, 0, 0, 0, 0,
  18446744073709551617, 55340232221128654851, 92233720368547758085, 0, 313594649253062377489, 0, 0, 0,
  4740813226943354765569, 0, 0, 0, 0, 0, 0, 0,
  1208944266358702884323329, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  79228162532711081671548469249, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  340282366920938463463374607431768211457, 1020847100762815390390123822295304634371, 1701411834604692317316873037158841057285, 0, 5784800237655953878877368326340059594769, 0, 0, 0,
  87452568298681185110087274109964430344449, 0, 0, 0, 0, 0, 0, 0,
  22301085480897544079999181647255793274257409, 66903256442692632239997544941767379822772227, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1461501637671185285124623296179657627091995721729, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  6277101735386680764176071790128604879584176795969512275969, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 26961182546904828537738537391980371258215391162282147304287118524415]

private def row (t : ℕ) : ℕ := endpointRows[t]?.getD 0

theorem result :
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
:= by
  refine ⟨8, 3, 57896044618658097718062594241192203324976060637122118558570561793271579252607, 26960771151934096847177478019416581461035814017144216361200477274112, 1533290713363659978728600198039440386662501531516960768, 1533290713363659978728600198039440386662501531516960768, 57896044618658097718062594241192203324976060637122118558570561793271579252607, row, by decide, by decide, ?_⟩
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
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
