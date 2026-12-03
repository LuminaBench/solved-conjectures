import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

def reverseDecimal (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

theorem check_reverseDecimal : reverseDecimal 25986 = 68952 := by decide

noncomputable def digitPolynomial (x : ℕ) : Polynomial ℚ := Nat.ofDigits Polynomial.X (Nat.digits 10 x)

theorem check_digitPolynomial : digitPolynomial 12 = Polynomial.X + 2 := by
  change 2 + Polynomial.X * (1 + Polynomial.X * 0) = _
  ring

#check (show Prop from
  ∀ N : ℕ, ∃ A B : ℕ, N < A ∧ 0 < B ∧ A % 10 = 7 ∧ B % 10 = 8 ∧ B = 858088 ∧ reverseDecimal A ≠ A ∧ reverseDecimal B ≠ B ∧
    reverseDecimal (A * B) = reverseDecimal A * reverseDecimal B ∧
    digitPolynomial A * digitPolynomial B ≠ digitPolynomial (A * B))

namespace ReversalPairs

private theorem dig7 : Nat.digits 10 7 = [7] := by
  exact Nat.digits_ofDigits 10 (by decide) [7] (by decide) (by intro h; exact Nat.succ_ne_zero _)

private theorem rev7 : reverseDecimal 7 = 7 := by
  rw [reverseDecimal,dig7]
  decide

private theorem dig70000007 : Nat.digits 10 70000007 = [7,0,0,0,0,0,0,7] := by
  exact Nat.digits_ofDigits 10 (by decide) [7,0,0,0,0,0,0,7] (by decide) (by intro h; exact Nat.succ_ne_zero _)

private theorem rev70000007 : reverseDecimal 70000007 = 70000007 := by
  rw [reverseDecimal,dig70000007]
  decide

private theorem dig6006616 : Nat.digits 10 6006616 = [6,1,6,6,0,0,6] := by
  exact Nat.digits_ofDigits 10 (by decide) [6,1,6,6,0,0,6] (by decide) (by intro h; exact Nat.succ_ne_zero _)

private theorem rev6006616 : reverseDecimal 6006616 = 6166006 := by
  rw [reverseDecimal,dig6006616]
  decide

private theorem dig60066166006616 : Nat.digits 10 60066166006616 = [6,1,6,6,0,0,6,6,1,6,6,0,0,6] := by
  exact Nat.digits_ofDigits 10 (by decide) [6,1,6,6,0,0,6,6,1,6,6,0,0,6] (by decide) (by intro h; exact Nat.succ_ne_zero _)

private theorem rev60066166006616 : reverseDecimal 60066166006616 = 61660066166006 := by
  rw [reverseDecimal,dig60066166006616]
  decide

private theorem dig858088 : Nat.digits 10 858088 = [8,8,0,8,5,8] := by
  exact Nat.digits_ofDigits 10 (by decide) [8,8,0,8,5,8] (by decide) (by intro h; exact Nat.succ_ne_zero _)

private theorem rev858088 : reverseDecimal 858088 = 880858 := by
  rw [reverseDecimal,dig858088]
  decide

private theorem reverse_blocks (a b k : ℕ) (hb : 0 < b) :
    reverseDecimal (a+10^((Nat.digits 10 a).length+k)*b) =
    reverseDecimal b + 10^((Nat.digits 10 b).length+k)*reverseDecimal a := by
  unfold reverseDecimal
  rw [← Nat.digits_append_zeroes_append_digits (by decide : 1 < 10) hb]
  simp [List.reverse_append,Nat.ofDigits_append,pow_add]
  ring

private theorem constant_cons (a : ℕ) (s : List ℕ) :
    (Nat.ofDigits (Polynomial.X : Polynomial ℚ) (a::s)).eval 0 = a := by
  simp [Nat.ofDigits,Polynomial.eval_add,Polynomial.eval_mul]

private theorem first_of_block {n a : ℕ} {rest front suffix : List ℕ}
    (hn : Nat.digits 10 n = front ++ suffix) (ha : front = a::rest) :
    (digitPolynomial n).eval 0 = a := by
  unfold digitPolynomial
  rw [hn,ha,List.cons_append]
  exact constant_cons _ _

private theorem bigger (k : ℕ) : k < 10^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < 10^(k+1) := by positivity
    rw [Nat.succ_add, pow_succ]
    omega

end ReversalPairs

private def rvA (N : ℕ) := 7+10^(N+8)*70000007

private theorem rvLarge (N : ℕ) : N < rvA N := by
  let X := 10^(N+8)
  let A := 7+X*70000007
  have hx : N < X := by
    have := ReversalPairs.bigger N
    dsimp [X]
    rw [show N+8=N+1+7 by omega,pow_add]
    omega
  change N < A
  dsimp [A]
  omega

private theorem rvData (N : ℕ) : reverseDecimal (rvA N) = 70000007 + 10^(N+15)*7 ∧ reverseDecimal (rvA N*858088) = 61660066166006 + 10^(N+15)*6166006 := by
  let X := 10^(N+8)
  let A := 7+X*70000007
  have hform : A*858088 = 6006616 + X*60066166006616 := by dsimp [A]; ring
  have la : (Nat.digits 10 7).length = 1 := by rw [ReversalPairs.dig7]; rfl
  have lc : (Nat.digits 10 6006616).length = 7 := by rw [ReversalPairs.dig6006616]; rfl
  have ea : 1+(N+7) = N+8 := by omega
  have ec : 7+(N+1) = N+8 := by omega
  have ar := ReversalPairs.reverse_blocks 7 70000007 (N+7) (by decide)
  have cr := ReversalPairs.reverse_blocks 6006616 60066166006616 (N+1) (by decide)
  have u : (Nat.digits 10 70000007).length = 8 := by rw [ReversalPairs.dig70000007]; rfl
  have v : (Nat.digits 10 60066166006616).length = 14 := by rw [ReversalPairs.dig60066166006616]; rfl
  rw [la,ea,u,show 8+(N+7)=N+15 by omega] at ar
  rw [lc,ec,v,show 14+(N+1)=N+15 by omega] at cr
  have ha : reverseDecimal A = 70000007 + 10^(N+15)*7 := by simpa only [ReversalPairs.rev7,ReversalPairs.rev70000007] using ar
  have hc : reverseDecimal (A*858088) = 61660066166006 + 10^(N+15)*6166006 := by
    rw [hform]
    simpa only [ReversalPairs.rev6006616,ReversalPairs.rev60066166006616] using cr
  exact ⟨ha,hc⟩

private theorem rvAsym (N : ℕ) : reverseDecimal (rvA N) ≠ rvA N := by
  rw [(rvData N).1]
  unfold rvA
  rw [pow_add,pow_add]
  norm_num
  have h : 0 < 10^N := by positivity
  omega

private theorem rvMult (N : ℕ) : reverseDecimal (rvA N * 858088) = reverseDecimal (rvA N) * reverseDecimal 858088 := by
  rw [(rvData N).2,(rvData N).1,ReversalPairs.rev858088]
  ring

private theorem units (n : ℕ) : (digitPolynomial n).eval 0 = (n % 10 : ℕ) := by
  unfold digitPolynomial
  rw [← Nat.head!_digits (n := n) (by decide : 10 ≠ 1)]
  cases Nat.digits 10 n with
  | nil => simp [Nat.ofDigits, List.head!]
  | cons a s => exact ReversalPairs.constant_cons a s

private theorem carry {a b : ℕ} (ha : a % 10 = 7) (hb : b % 10 = 8) :
    digitPolynomial a * digitPolynomial b ≠ digitPolynomial (a*b) := by
  intro h
  have e := congrArg (Polynomial.eval (0:ℚ)) h
  rw [Polynomial.eval_mul, units, units, units] at e
  rw [Nat.mul_mod,ha,hb] at e
  norm_num at e

private theorem rvPoly (N : ℕ) : digitPolynomial (rvA N) * digitPolynomial 858088 ≠ digitPolynomial (rvA N * 858088) := by
  apply carry (hb := by decide)
  unfold rvA
  rw [show N+8=(N+7)+1 by omega, pow_succ]
  omega

theorem result :
  ∀ N : ℕ, ∃ A B : ℕ, N < A ∧ 0 < B ∧ A % 10 = 7 ∧ B % 10 = 8 ∧ B = 858088 ∧ reverseDecimal A ≠ A ∧ reverseDecimal B ≠ B ∧
    reverseDecimal (A * B) = reverseDecimal A * reverseDecimal B ∧
    digitPolynomial A * digitPolynomial B ≠ digitPolynomial (A * B)
:= by
  intro N
  have unitsA : rvA N % 10 = 7 := by
    unfold rvA
    rw [show N+8=(N+7)+1 by omega, pow_succ]
    omega
  exact ⟨rvA N,858088,rvLarge N,by decide,unitsA,by decide,rfl,rvAsym N,fun h => (by decide : 880858 ≠ 858088) (ReversalPairs.rev858088.symm.trans h),rvMult N,rvPoly N⟩

#print axioms result
