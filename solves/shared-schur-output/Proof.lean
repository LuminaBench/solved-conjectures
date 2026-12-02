import Mathlib.Tactic
set_option autoImplicit false

def forced (c k N : ℤ) : Prop :=
  ∀ f : ℤ → Bool, ∃ x u y v z : ℤ,
    x ∈ Set.Icc 1 N ∧ u ∈ Set.Icc 1 N ∧ y ∈ Set.Icc 1 N ∧
    v ∈ Set.Icc 1 N ∧ z ∈ Set.Icc 1 N ∧
    x + u + c = z ∧ y + v + k = z ∧
    f x = f z ∧ f u = f z ∧ f y = f z ∧ f v = f z

theorem check_forced : forced (-1) (-1) 1 := by
  intro f
  refine ⟨1, 1, 1, 1, 1, ?_⟩
  norm_num

#check (show Prop from
  ∀ c k N : ℤ, -1 ≤ c → c ≤ k → 1 ≤ N →
    (forced c k N ↔ c % 2 = k % 2 ∧ 4*k+5 ≤ N))

private structure Entry where
  a : Fin 45
  b : Fin 45
  y : Fin 45
  v : Fin 45
  z : Fin 45

private def cx (i : Fin 45) : ℤ := (i.val / 9 : ℕ)
private def cy (i : Fin 45) : ℤ := (i.val % 9 : ℕ)

private def fits (e : Entry) : Prop :=
  cx e.a + cx e.b + 1 = cx e.z ∧ cy e.a + cy e.b = cy e.z ∧
  cx e.y + cx e.v + 1 = cx e.z ∧ cy e.y + cy e.v + 2 = cy e.z

private instance (e : Entry) : Decidable (fits e) := by unfold fits; infer_instance

private def inside (e : Entry) (xs : List (Fin 45)) : Prop :=
  e.a ∈ xs ∧ e.b ∈ xs ∧ e.y ∈ xs ∧ e.v ∈ xs ∧ e.z ∈ xs

private instance (e : Entry) (xs : List (Fin 45)) : Decidable (inside e xs) := by
  unfold inside
  infer_instance

private def uniform (e : Entry) (f : Fin 45 → Bool) : Prop :=
  f e.a = f e.z ∧ f e.b = f e.z ∧ f e.y = f e.z ∧ f e.v = f e.z

private theorem same_of_inside {e : Entry} {xs : List (Fin 45)} {f : Fin 45 → Bool}
    {b : Bool} (h : inside e xs) (hxs : ∀ i ∈ xs, f i = b) : uniform e f := by
  obtain ⟨ha,hb,hy,hv,hz⟩ := h
  exact ⟨(hxs _ ha).trans (hxs _ hz).symm, (hxs _ hb).trans (hxs _ hz).symm,
    (hxs _ hy).trans (hxs _ hz).symm, (hxs _ hv).trans (hxs _ hz).symm⟩

private inductive Branch where
  | hit (row : ℕ)
  | ask (i : Fin 45) (yes no : Branch)

private def sample : ℕ → Entry
  | 0 => ⟨1, 1, 0, 0, 11⟩
  | 1 => ⟨2, 0, 0, 0, 11⟩
  | 2 => ⟨3, 0, 1, 0, 12⟩
  | 3 => ⟨2, 2, 2, 0, 13⟩
  | 4 => ⟨2, 2, 1, 1, 13⟩
  | 5 => ⟨3, 1, 1, 1, 13⟩
  | 6 => ⟨4, 0, 1, 1, 13⟩
  | 7 => ⟨4, 1, 2, 1, 14⟩
  | 8 => ⟨3, 3, 2, 2, 15⟩
  | 9 => ⟨4, 2, 2, 2, 15⟩
  | 10 => ⟨3, 3, 4, 0, 15⟩
  | 11 => ⟨6, 0, 2, 2, 15⟩
  | 12 => ⟨6, 0, 4, 0, 15⟩
  | 13 => ⟨4, 4, 3, 3, 17⟩
  | 14 => ⟨6, 2, 3, 3, 17⟩
  | 15 => ⟨8, 0, 6, 0, 17⟩
  | 16 => ⟨9, 2, 9, 0, 20⟩
  | 17 => ⟨11, 0, 9, 0, 20⟩
  | 18 => ⟨11, 1, 9, 1, 21⟩
  | 19 => ⟨12, 0, 10, 0, 21⟩
  | 20 => ⟨10, 3, 10, 1, 22⟩
  | 21 => ⟨11, 2, 9, 2, 22⟩
  | 22 => ⟨12, 1, 9, 2, 22⟩
  | 23 => ⟨12, 1, 10, 1, 22⟩
  | 24 => ⟨13, 0, 11, 0, 22⟩
  | 25 => ⟨10, 4, 10, 2, 23⟩
  | 26 => ⟨10, 4, 9, 3, 23⟩
  | 27 => ⟨11, 3, 9, 3, 23⟩
  | 28 => ⟨12, 2, 12, 0, 23⟩
  | 29 => ⟨12, 2, 10, 2, 23⟩
  | 30 => ⟨12, 2, 11, 1, 23⟩
  | 31 => ⟨14, 0, 12, 0, 23⟩
  | 32 => ⟨11, 6, 11, 4, 26⟩
  | 33 => ⟨9, 8, 11, 4, 26⟩
  | 34 => ⟨11, 6, 12, 3, 26⟩
  | 35 => ⟨13, 4, 13, 2, 26⟩
  | 36 => ⟨11, 6, 13, 2, 26⟩
  | 37 => ⟨13, 4, 12, 3, 26⟩
  | 38 => ⟨14, 3, 14, 1, 26⟩
  | 39 => ⟨15, 2, 13, 2, 26⟩
  | 40 => ⟨15, 2, 14, 1, 26⟩
  | 41 => ⟨17, 0, 14, 1, 26⟩
  | 42 => ⟨17, 0, 15, 0, 26⟩
  | 43 => ⟨12, 12, 11, 11, 33⟩
  | 44 => ⟨12, 12, 13, 9, 33⟩
  | 45 => ⟨14, 10, 11, 11, 33⟩
  | 46 => ⟨15, 9, 13, 9, 33⟩
  | 47 => ⟨20, 4, 13, 9, 33⟩
  | 48 => ⟨21, 3, 21, 1, 33⟩
  | 49 => ⟨21, 3, 11, 11, 33⟩
  | 50 => ⟨21, 3, 20, 2, 33⟩
  | 51 => ⟨12, 12, 22, 0, 33⟩
  | 52 => ⟨22, 2, 20, 2, 33⟩
  | 53 => ⟨22, 2, 21, 1, 33⟩
  | 54 => ⟨21, 3, 22, 0, 33⟩
  | 55 => ⟨23, 1, 11, 11, 33⟩
  | 56 => ⟨23, 1, 21, 1, 33⟩
  | 57 => ⟨23, 1, 22, 0, 33⟩
  | 58 => ⟨21, 14, 21, 12, 44⟩
  | 59 => ⟨20, 15, 21, 12, 44⟩
  | 60 => ⟨20, 15, 22, 11, 44⟩
  | 61 => ⟨26, 9, 21, 12, 44⟩
  | 62 => ⟨26, 9, 23, 10, 44⟩
  | 63 => ⟨33, 2, 33, 0, 44⟩
  | 64 => ⟨22, 13, 33, 0, 44⟩
  | 65 => ⟨26, 9, 33, 0, 44⟩
  | _ => ⟨0,0,0,0,0⟩

private def verify (t : Branch) (yes no : List (Fin 45)) : Bool :=
  match t with
  | .hit j => decide (fits (sample j) ∧ (inside (sample j) yes ∨ inside (sample j) no))
  | .ask i a b => verify a (i :: yes) no && verify b yes (i :: no)

private theorem sound (t : Branch) (f : Fin 45 → Bool) (yes no : List (Fin 45))
    (h : verify t yes no = true) (hy : ∀ i ∈ yes, f i = true)
    (hn : ∀ i ∈ no, f i = false) : ∃ e, fits e ∧ uniform e f := by
  induction t generalizing yes no with
  | hit j =>
    have h' := of_decide_eq_true h
    obtain ⟨hf, hin | hin⟩ := h'
    · exact ⟨_, hf, same_of_inside hin hy⟩
    · exact ⟨_, hf, same_of_inside hin hn⟩
  | ask i a b ha hb =>
    obtain ⟨hyes,hno⟩ := Bool.and_eq_true_iff.mp h
    cases hi : f i with
    | false =>
      apply hb yes (i :: no) hno hy
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hn _ hj
    | true =>
      apply ha (i :: yes) no hyes _ hn
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hy _ hj

private def certificate : Branch :=
  (.ask 2 (.ask 0 (.ask 11 (.hit 1) (.ask 13 (.hit 3) (.ask 33 (.ask 44 (.hit 63) (.ask 3 (.ask 15 (.hit 8) (.ask 1 (.ask 12 (.hit 2) (.ask 21 (.hit 48) (.ask 14 (.ask 4 (.hit 7) (.ask 26 (.hit 38) (.ask 6 (.ask 17 (.hit 14) (.ask 20 (.ask 9 (.hit 16) (.hit 61)) (.hit 59))) (.hit 32)))) (.hit 58)))) (.ask 12 (.ask 23 (.hit 28) (.ask 22 (.hit 51) (.ask 20 (.ask 9 (.hit 16) (.ask 21 (.hit 50) (.hit 18))) (.hit 60)))) (.ask 21 (.ask 20 (.hit 50) (.ask 22 (.hit 54) (.hit 60))) (.ask 9 (.ask 20 (.hit 16) (.hit 59)) (.hit 18)))))) (.ask 1 (.ask 12 (.ask 23 (.hit 28) (.ask 9 (.ask 20 (.hit 16) (.ask 22 (.hit 22) (.ask 15 (.ask 4 (.hit 9) (.ask 6 (.hit 11) (.ask 17 (.ask 26 (.hit 42) (.hit 32)) (.hit 13)))) (.hit 60)))) (.hit 27))) (.ask 4 (.ask 14 (.hit 7) (.ask 15 (.hit 9) (.ask 21 (.ask 22 (.hit 53) (.ask 23 (.hit 56) (.ask 9 (.ask 20 (.hit 16) (.hit 60)) (.hit 27)))) (.hit 58)))) (.ask 17 (.ask 26 (.ask 14 (.hit 41) (.ask 15 (.hit 42) (.ask 21 (.ask 22 (.hit 53) (.ask 23 (.hit 56) (.ask 9 (.ask 20 (.hit 16) (.hit 60)) (.hit 27)))) (.hit 58)))) (.hit 37)) (.hit 13)))) (.hit 5)))) (.ask 12 (.ask 23 (.hit 28) (.ask 1 (.ask 3 (.hit 2) (.ask 9 (.ask 20 (.hit 16) (.ask 22 (.hit 22) (.ask 21 (.ask 10 (.hit 19) (.ask 14 (.ask 4 (.hit 7) (.ask 17 (.ask 26 (.hit 41) (.ask 6 (.ask 15 (.hit 11) (.ask 8 (.hit 15) (.ask 44 (.hit 58) (.hit 60)))) (.hit 32))) (.hit 13))) (.hit 45))) (.hit 49)))) (.hit 27))) (.hit 55))) (.hit 43))))) (.ask 1 (.ask 13 (.hit 4) (.ask 33 (.ask 11 (.ask 12 (.hit 43) (.ask 23 (.hit 55) (.ask 14 (.ask 4 (.hit 7) (.ask 10 (.hit 45) (.ask 21 (.ask 9 (.hit 18) (.ask 3 (.hit 48) (.hit 26))) (.hit 19)))) (.hit 31)))) (.ask 22 (.ask 20 (.hit 52) (.ask 9 (.ask 12 (.hit 22) (.ask 21 (.hit 53) (.ask 10 (.ask 3 (.hit 20) (.ask 4 (.ask 14 (.hit 7) (.ask 15 (.hit 9) (.ask 23 (.hit 25) (.hit 31)))) (.ask 15 (.ask 17 (.ask 26 (.ask 14 (.hit 40) (.ask 23 (.ask 44 (.hit 62) (.hit 58)) (.hit 31))) (.hit 37)) (.hit 13)) (.hit 10)))) (.hit 19)))) (.hit 17))) (.hit 24))) (.ask 12 (.ask 22 (.ask 9 (.hit 22) (.ask 10 (.hit 23) (.ask 15 (.ask 3 (.hit 8) (.ask 4 (.hit 9) (.ask 17 (.ask 23 (.ask 11 (.hit 30) (.ask 20 (.ask 14 (.ask 26 (.hit 40) (.ask 6 (.ask 8 (.ask 21 (.ask 44 (.hit 58) (.hit 65)) (.hit 49)) (.hit 33)) (.hit 32))) (.hit 45)) (.hit 17))) (.hit 26)) (.hit 13)))) (.hit 46)))) (.ask 11 (.ask 23 (.hit 30) (.ask 44 (.ask 15 (.ask 3 (.hit 8) (.ask 4 (.hit 9) (.ask 17 (.ask 21 (.ask 9 (.hit 18) (.ask 10 (.ask 20 (.hit 59) (.hit 47)) (.hit 26))) (.hit 54)) (.hit 13)))) (.ask 9 (.ask 21 (.hit 18) (.ask 3 (.ask 4 (.ask 14 (.hit 7) (.ask 17 (.hit 13) (.ask 26 (.ask 6 (.hit 32) (.ask 8 (.hit 33) (.hit 15))) (.hit 42)))) (.ask 6 (.ask 17 (.hit 14) (.ask 26 (.hit 34) (.hit 42))) (.hit 12))) (.hit 54))) (.hit 46))) (.hit 64))) (.hit 24))) (.ask 11 (.ask 9 (.ask 21 (.hit 18) (.ask 10 (.ask 22 (.hit 21) (.hit 51)) (.hit 19))) (.hit 44)) (.hit 43))))) (.ask 11 (.ask 3 (.ask 15 (.hit 8) (.ask 33 (.ask 12 (.hit 43) (.ask 21 (.hit 49) (.ask 10 (.ask 14 (.hit 45) (.ask 23 (.ask 4 (.hit 25) (.ask 13 (.ask 6 (.ask 17 (.hit 14) (.ask 9 (.hit 27) (.ask 26 (.hit 36) (.hit 41)))) (.hit 12)) (.hit 6))) (.hit 31))) (.hit 19)))) (.ask 4 (.ask 17 (.hit 13) (.ask 26 (.ask 6 (.hit 32) (.ask 8 (.ask 9 (.hit 33) (.ask 13 (.hit 35) (.hit 46))) (.hit 15))) (.hit 42))) (.ask 13 (.ask 6 (.ask 17 (.hit 14) (.ask 26 (.hit 36) (.hit 42))) (.hit 12)) (.hit 6))))) (.ask 12 (.ask 13 (.ask 33 (.hit 43) (.ask 21 (.ask 26 (.ask 4 (.hit 35) (.ask 15 (.hit 39) (.hit 10))) (.ask 14 (.ask 44 (.hit 58) (.ask 9 (.ask 22 (.hit 21) (.ask 10 (.ask 23 (.hit 29) (.hit 57)) (.hit 20))) (.hit 65))) (.hit 38))) (.hit 48))) (.hit 5)) (.hit 2))) (.hit 0)))) (.ask 0 (.ask 1 (.ask 11 (.hit 0) (.ask 3 (.ask 12 (.hit 2) (.ask 13 (.hit 5) (.ask 33 (.ask 21 (.hit 48) (.ask 26 (.ask 14 (.hit 38) (.ask 44 (.ask 9 (.hit 65) (.ask 22 (.ask 10 (.hit 20) (.ask 23 (.hit 57) (.hit 29))) (.hit 21))) (.hit 58))) (.ask 4 (.ask 15 (.hit 10) (.hit 39)) (.hit 35)))) (.hit 43)))) (.ask 15 (.ask 33 (.ask 4 (.ask 13 (.hit 6) (.ask 6 (.hit 12) (.ask 17 (.ask 26 (.hit 42) (.hit 36)) (.hit 14)))) (.ask 17 (.ask 26 (.hit 42) (.ask 6 (.ask 8 (.hit 15) (.ask 9 (.ask 13 (.hit 46) (.hit 35)) (.hit 33))) (.hit 32))) (.hit 13))) (.ask 12 (.ask 21 (.ask 10 (.hit 19) (.ask 14 (.ask 23 (.hit 31) (.ask 4 (.ask 13 (.hit 6) (.ask 6 (.hit 12) (.ask 17 (.ask 9 (.ask 26 (.hit 41) (.hit 36)) (.hit 27)) (.hit 14)))) (.hit 25))) (.hit 45))) (.hit 49)) (.hit 43))) (.hit 8)))) (.ask 13 (.ask 33 (.ask 12 (.ask 11 (.hit 43) (.ask 9 (.hit 44) (.ask 21 (.ask 10 (.hit 19) (.ask 22 (.hit 51) (.hit 21))) (.hit 18)))) (.ask 22 (.ask 11 (.hit 24) (.ask 23 (.ask 44 (.hit 64) (.ask 15 (.ask 9 (.hit 46) (.ask 21 (.ask 3 (.hit 54) (.ask 4 (.ask 6 (.hit 12) (.ask 17 (.ask 26 (.hit 42) (.hit 34)) (.hit 14))) (.ask 14 (.ask 17 (.ask 26 (.hit 42) (.ask 6 (.ask 8 (.hit 15) (.hit 33)) (.hit 32))) (.hit 13)) (.hit 7)))) (.hit 18))) (.ask 3 (.ask 4 (.ask 17 (.hit 13) (.ask 21 (.hit 54) (.ask 9 (.ask 10 (.hit 26) (.ask 20 (.hit 47) (.hit 59))) (.hit 18)))) (.hit 9)) (.hit 8)))) (.hit 30))) (.ask 9 (.ask 10 (.ask 15 (.hit 46) (.ask 3 (.ask 4 (.ask 17 (.hit 13) (.ask 23 (.hit 26) (.ask 11 (.ask 20 (.hit 17) (.ask 14 (.hit 45) (.ask 26 (.ask 6 (.hit 32) (.ask 8 (.hit 33) (.ask 21 (.hit 49) (.ask 44 (.hit 65) (.hit 58))))) (.hit 40)))) (.hit 30)))) (.hit 9)) (.hit 8))) (.hit 23)) (.hit 22)))) (.ask 11 (.ask 22 (.hit 24) (.ask 20 (.ask 9 (.hit 17) (.ask 12 (.ask 21 (.ask 10 (.hit 19) (.ask 3 (.ask 4 (.ask 15 (.hit 10) (.ask 17 (.hit 13) (.ask 26 (.hit 37) (.ask 14 (.ask 23 (.hit 31) (.ask 44 (.hit 58) (.hit 62))) (.hit 40))))) (.ask 14 (.ask 15 (.ask 23 (.hit 31) (.hit 25)) (.hit 9)) (.hit 7))) (.hit 20))) (.hit 53)) (.hit 22))) (.hit 52))) (.ask 12 (.ask 23 (.ask 14 (.hit 31) (.ask 4 (.ask 10 (.ask 21 (.hit 19) (.ask 9 (.ask 3 (.hit 26) (.hit 48)) (.hit 18))) (.hit 45)) (.hit 7))) (.hit 55)) (.hit 43)))) (.hit 4))) (.ask 11 (.ask 13 (.ask 33 (.ask 12 (.hit 43) (.ask 23 (.ask 1 (.hit 55) (.ask 3 (.ask 9 (.hit 27) (.ask 20 (.ask 22 (.ask 21 (.hit 49) (.ask 10 (.ask 14 (.hit 45) (.ask 4 (.ask 17 (.hit 13) (.ask 26 (.ask 6 (.hit 32) (.ask 15 (.ask 8 (.ask 44 (.hit 60) (.hit 58)) (.hit 15)) (.hit 11))) (.hit 41))) (.hit 7))) (.hit 19))) (.hit 22)) (.hit 16))) (.hit 2))) (.hit 28))) (.ask 44 (.ask 3 (.ask 1 (.hit 5) (.ask 12 (.ask 4 (.ask 17 (.hit 13) (.ask 26 (.hit 37) (.ask 14 (.ask 15 (.ask 21 (.hit 58) (.ask 22 (.ask 23 (.ask 9 (.hit 27) (.ask 20 (.hit 60) (.hit 16))) (.hit 56)) (.hit 53))) (.hit 42)) (.hit 41)))) (.ask 14 (.ask 15 (.ask 21 (.hit 58) (.ask 22 (.ask 23 (.ask 9 (.hit 27) (.ask 20 (.hit 60) (.hit 16))) (.hit 56)) (.hit 53))) (.hit 9)) (.hit 7))) (.ask 23 (.ask 9 (.hit 27) (.ask 20 (.ask 22 (.ask 15 (.hit 60) (.ask 4 (.ask 6 (.ask 17 (.hit 13) (.ask 26 (.hit 32) (.hit 42))) (.hit 11)) (.hit 9))) (.hit 22)) (.hit 16))) (.hit 28)))) (.ask 15 (.ask 1 (.ask 12 (.ask 21 (.ask 9 (.hit 18) (.ask 20 (.hit 59) (.hit 16))) (.ask 20 (.ask 22 (.hit 60) (.hit 54)) (.hit 50))) (.ask 23 (.ask 22 (.ask 20 (.hit 60) (.ask 9 (.ask 21 (.hit 18) (.hit 50)) (.hit 16))) (.hit 51)) (.hit 28))) (.ask 12 (.ask 21 (.ask 14 (.hit 58) (.ask 4 (.ask 26 (.ask 6 (.hit 32) (.ask 17 (.ask 20 (.hit 59) (.ask 9 (.hit 61) (.hit 16))) (.hit 14))) (.hit 38)) (.hit 7))) (.hit 48)) (.hit 2))) (.hit 8))) (.hit 63))) (.hit 3)) (.hit 1))))

private theorem checked : verify certificate [] [] = true := by decide +kernel

private theorem upper {c k N : ℤ} (hc : -1 ≤ c) (hk : c ≤ k)
    (hp : c % 2 = k % 2) (hN : 4*k+5 ≤ N) : forced c k N := by
  intro f
  let d : ℤ := (k-c)/2
  have hd : 2*d = k-c := by dsimp [d]; omega
  have hd0 : 0 ≤ d := by omega
  let P (i : Fin 45) : ℤ := 1 + cx i*(c+1) + cy i*d
  have bounded (i : Fin 45) : P i ∈ Set.Icc 1 N := by
    have bounds : ∀ j : Fin 45, 0 ≤ cx j ∧ cx j ≤ 4 ∧ 0 ≤ cy j ∧ cy j ≤ 8 := by decide +kernel
    obtain ⟨ha,hA,hb,hB⟩ := bounds i
    change 1 ≤ 1 + cx i*(c+1) + cy i*d ∧ 1 + cx i*(c+1) + cy i*d ≤ N
    constructor
    · nlinarith [mul_nonneg ha (show 0 ≤ c+1 by omega), mul_nonneg hb hd0]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ c+1 by omega),
        mul_nonneg (sub_nonneg.mpr hB) hd0]
  obtain ⟨e,hf,hm⟩ := sound certificate (fun i => f (P i)) [] [] checked (by simp) (by simp)
  obtain ⟨s1,s2,s3,s4⟩ := hf
  refine ⟨P e.a, P e.b, P e.y, P e.v, P e.z, bounded _, bounded _, bounded _, bounded _,
    bounded _, ?_, ?_, hm⟩
  · dsimp [P]
    linear_combination (c+1)*s1 + d*s2
  · dsimp [P]
    linear_combination (c+1)*s3 + d*s4 - hd

private theorem parity_of_forced {c k N : ℤ} (h : forced c k N) : c % 2 = k % 2 := by
  obtain ⟨x,u,y,v,z,_,_,_,_,_,ec,ek,hx,hu,hy,hv⟩ := h (fun t => decide (t % 2 = 0))
  by_cases hz : z % 2 = 0 <;> simp [hz] at hx hu hy hv <;> omega

private theorem lower {c k N : ℤ} (h : forced c k N) : 4*k+5 ≤ N := by
  obtain ⟨x,u,y,v,z,_,_,⟨hy1,hyN⟩,⟨hv1,hvN⟩,⟨hz1,hzN⟩,_,ek,_,_,hy,hv⟩ :=
    h (fun t => decide (k+2 ≤ t ∧ t < 3*k+4))
  by_cases hz : k+2 ≤ z ∧ z < 3*k+4 <;> simp [hz] at hy hv <;> omega

theorem result :
  ∀ c k N : ℤ, -1 ≤ c → c ≤ k → 1 ≤ N →
    (forced c k N ↔ c % 2 = k % 2 ∧ 4*k+5 ≤ N)
:= by
  intro c k N hc hk _
  constructor
  · intro h
    exact ⟨parity_of_forced h, lower h⟩
  · rintro ⟨hp,hN⟩
    exact upper hc hk hp hN

#print axioms result
