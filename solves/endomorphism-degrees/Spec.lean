import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

set_option autoImplicit false

def zeroProduct (m f g : ℕ) : Bool :=
  let a := f / m % 2
  let b := f / (2*m) % 2
  let c := (m/2) * (f / (4*m) % 2)
  let d := f % m
  let e := g / m % 2
  let v := g / (2*m) % 2
  let w := (m/2) * (g / (4*m) % 2)
  let z := g % m
  (a*e+b*w)%2 == 0 && (a*v+b*z)%2 == 0 &&
    (c*e+d*w)%m == 0 && (c*v+d*z)%m == 0

theorem check_zeroProduct : zeroProduct 8 16 2 = true ∧ zeroProduct 8 16 1 = false := by decide

def degreeCount (m f : ℕ) (incoming strict : Bool) : ℕ :=
  ((List.range (8*m)).countP (fun g =>
    (!(strict) || (g != 0 && g != f)) &&
    (if incoming then zeroProduct m g f else zeroProduct m f g)))

theorem check_degreeCount : degreeCount 8 16 false false = 32 ∧ degreeCount 8 16 true false = 16 := by decide

#check (show Prop from
  ¬ ∀ y p : ℕ, 1 ≤ y → p.Prime → 3 ≤ p →
    let m := 2^y*p
    let S : Set ℕ := {d | ∃ f, 0<f ∧ f<8*m ∧
      (1 < degreeCount m f false false ∨ 1 < degreeCount m f true false) ∧
      d = degreeCount m f false true}
    IsGreatest S (2^(y+3)*p) ∧ IsLeast S (if p=3 then 3 else 4))
