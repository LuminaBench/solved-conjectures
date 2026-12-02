import Mathlib.Tactic
set_option autoImplicit false

def forced (c k N : ℤ) : Prop :=
  ∀ f : ℤ → Bool, ∃ x u y v z : ℤ,
    x ∈ Set.Icc 1 N ∧ u ∈ Set.Icc 1 N ∧ y ∈ Set.Icc 1 N ∧
    v ∈ Set.Icc 1 N ∧ z ∈ Set.Icc 1 N ∧
    x + z + c = u ∧ y + z + k = v ∧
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
  cx e.a + cx e.z + 1 = cx e.b ∧ cy e.a + cy e.z = cy e.b ∧
  cx e.y + cx e.z + 1 = cx e.v ∧ cy e.y + cy e.z + 2 = cy e.v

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
  | 0 => ⟨2, 11, 0, 11, 0⟩
  | 1 => ⟨0, 9, 0, 11, 0⟩
  | 2 => ⟨2, 13, 0, 13, 2⟩
  | 3 => ⟨3, 13, 1, 13, 1⟩
  | 4 => ⟨4, 14, 1, 13, 1⟩
  | 5 => ⟨3, 15, 1, 15, 3⟩
  | 6 => ⟨2, 13, 2, 15, 2⟩
  | 7 => ⟨0, 13, 0, 15, 4⟩
  | 8 => ⟨3, 15, 0, 14, 3⟩
  | 9 => ⟨1, 14, 0, 15, 4⟩
  | 10 => ⟨1, 11, 10, 22, 1⟩
  | 11 => ⟨2, 13, 9, 22, 2⟩
  | 12 => ⟨13, 22, 11, 22, 0⟩
  | 13 => ⟨13, 22, 3, 14, 0⟩
  | 14 => ⟨5, 24, 3, 24, 10⟩
  | 15 => ⟨11, 24, 9, 24, 4⟩
  | 16 => ⟨14, 24, 2, 14, 1⟩
  | 17 => ⟨2, 14, 10, 24, 3⟩
  | 18 => ⟨3, 14, 11, 24, 2⟩
  | 19 => ⟨15, 24, 0, 11, 0⟩
  | 20 => ⟨2, 22, 2, 24, 11⟩
  | 21 => ⟨0, 22, 0, 24, 13⟩
  | 22 => ⟨13, 33, 11, 33, 11⟩
  | 23 => ⟨0, 9, 22, 33, 0⟩
  | 24 => ⟨22, 33, 9, 22, 2⟩
  | 25 => ⟨2, 22, 11, 33, 11⟩
  | 26 => ⟨5, 14, 22, 33, 0⟩
  | 27 => ⟨4, 24, 11, 33, 11⟩
  | 28 => ⟨2, 24, 9, 33, 13⟩
  | 29 => ⟨24, 33, 22, 33, 0⟩
  | 30 => ⟨2, 22, 22, 44, 11⟩
  | 31 => ⟨13, 44, 11, 44, 22⟩
  | 32 => ⟨11, 44, 9, 44, 24⟩
  | 33 => ⟨2, 44, 0, 44, 33⟩
  | 34 => ⟨24, 33, 33, 44, 0⟩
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
  (.ask 0 (.ask 11 (.ask 2 (.hit 0) (.ask 9 (.hit 1) (.ask 13 (.ask 22 (.hit 12) (.ask 33 (.hit 22) (.hit 24))) (.ask 15 (.ask 22 (.ask 24 (.hit 19) (.ask 33 (.ask 1 (.ask 3 (.hit 5) (.ask 10 (.hit 10) (.ask 5 (.ask 14 (.hit 26) (.hit 17)) (.hit 14)))) (.ask 3 (.ask 14 (.hit 8) (.hit 16)) (.hit 3))) (.hit 28))) (.hit 11)) (.hit 6))))) (.ask 13 (.ask 2 (.hit 2) (.ask 22 (.ask 24 (.hit 21) (.ask 14 (.ask 3 (.hit 13) (.ask 4 (.ask 1 (.hit 4) (.ask 15 (.hit 7) (.hit 5))) (.ask 9 (.ask 33 (.hit 23) (.hit 27)) (.hit 15)))) (.ask 1 (.ask 3 (.hit 3) (.hit 18)) (.hit 16)))) (.ask 24 (.ask 33 (.ask 44 (.hit 34) (.hit 30)) (.hit 25)) (.hit 20)))) (.ask 33 (.ask 22 (.ask 9 (.hit 23) (.ask 24 (.hit 29) (.ask 4 (.ask 44 (.ask 2 (.hit 33) (.ask 15 (.ask 14 (.ask 3 (.hit 8) (.ask 1 (.hit 9) (.hit 3))) (.ask 1 (.ask 3 (.hit 5) (.hit 18)) (.hit 16))) (.hit 6))) (.hit 32)) (.hit 15)))) (.ask 44 (.ask 2 (.hit 33) (.ask 15 (.ask 9 (.ask 24 (.hit 34) (.hit 20)) (.hit 11)) (.hit 6))) (.hit 31))) (.hit 22)))) (.ask 11 (.ask 13 (.ask 33 (.hit 22) (.ask 22 (.ask 44 (.hit 31) (.ask 2 (.ask 15 (.hit 6) (.ask 9 (.hit 11) (.ask 24 (.hit 20) (.hit 34)))) (.hit 33))) (.ask 9 (.ask 24 (.ask 4 (.hit 15) (.ask 44 (.hit 32) (.ask 2 (.ask 15 (.hit 6) (.ask 14 (.ask 1 (.hit 16) (.ask 3 (.hit 18) (.hit 5))) (.ask 3 (.ask 1 (.hit 3) (.hit 9)) (.hit 8)))) (.hit 33)))) (.hit 29)) (.hit 23)))) (.ask 2 (.ask 22 (.ask 24 (.hit 20) (.ask 33 (.hit 25) (.ask 44 (.hit 30) (.hit 34)))) (.ask 24 (.ask 14 (.ask 1 (.hit 16) (.ask 3 (.hit 18) (.hit 3))) (.ask 3 (.ask 4 (.ask 9 (.hit 15) (.ask 33 (.hit 27) (.hit 23))) (.ask 1 (.ask 15 (.hit 5) (.hit 7)) (.hit 4))) (.hit 13))) (.hit 21))) (.hit 2))) (.ask 2 (.ask 9 (.ask 13 (.ask 15 (.hit 6) (.ask 22 (.hit 11) (.ask 24 (.ask 33 (.hit 28) (.ask 1 (.ask 3 (.hit 3) (.ask 14 (.hit 16) (.hit 8))) (.ask 3 (.ask 10 (.ask 5 (.hit 14) (.ask 14 (.hit 17) (.hit 26))) (.hit 10)) (.hit 5)))) (.hit 19)))) (.ask 22 (.ask 33 (.hit 24) (.hit 22)) (.hit 12))) (.hit 1)) (.hit 0))))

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
