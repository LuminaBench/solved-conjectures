import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

def trailingCount (b n : ℕ) : ℕ :=
  Nat.findGreatest (fun e => b^e ∣ n.factorial) (Nat.log b n.factorial)

theorem check_trailingCount : trailingCount 10 10 = 2 := by decide +kernel

def slopeDen (b : ℕ) : ℕ :=
  b.primeFactors.sup fun p => b.factorization p * (p-1)

theorem check_slopeDen : slopeDen 10 = 4 := by decide +kernel

def prefixNumeral (b k : ℕ) : ℕ :=
  let u := b^k
  let d := slopeDen b
  if d ∣ u then u/d-1 else u/d

theorem check_prefixNumeral : prefixNumeral 10 6 = 249999 := by decide +kernel

#check (show Prop from
  ∀ b k : ℕ, 2 ≤ b → 0 < k →
    ((Finset.range k).filter fun j =>
      trailingCount b (b^k) / b^j % b ≠ prefixNumeral b k / b^j % b).card ≤
        (b.digits k).length+1)
