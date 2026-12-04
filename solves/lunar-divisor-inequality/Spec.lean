import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

def decimalDigit (n i : ℕ) : ℕ := n / 10^i % 10

theorem check_decimalDigit : decimalDigit 169 1 = 6 := by decide

def productDigit (a b k : ℕ) : ℕ :=
  (Finset.range (k+1)).sup fun i => min (decimalDigit a i) (decimalDigit b (k-i))

theorem check_productDigit : productDigit 169 248 2 = 4 := by decide

def lunarDivisors (n : ℕ) : Finset ℕ :=
  let k := Nat.log 10 n+1
  (Finset.Ico 1 (10^k)).filter fun d =>
    ((Finset.Ico 1 (10^k)).filter fun m : ℕ =>
      ∀ j : Fin (2*k), productDigit d m j.val = decimalDigit n j.val).Nonempty

theorem check_lunarDivisors : (lunarDivisors 2).card = 8 := by decide +kernel

def lunarSigma (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.log 10 n+1), (lunarDivisors n).sup (fun d => decimalDigit d i) * 10^i

theorem check_lunarSigma : lunarSigma 2 = 9 := by decide +kernel

#check (show Prop from
  ∀ n : ℕ, 1 < n → (lunarDivisors n).card < lunarSigma n)
