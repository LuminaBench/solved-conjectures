import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false

def blockIndex (k : ℕ) (s : ℤ) : ℕ := ((2:ℤ)^k-s).toNat

theorem check_blockIndex : blockIndex 3 0 = 8 := by decide

#check (show Prop from
  ∃ (a f : ℕ → ℕ) (s chi : ℤ),
    (∀ g : ℕ → ℕ, g=a ∨ g=f →
      g 0=0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i<j → j<k → g i+g k≠2*g j) ∧
      ∃ N : ℕ, ∀ n≥N, IsLeast
        {z : ℕ | g n<z ∧ ∀ i j : ℕ, i<j → j≤n → g i+z≠2*g j}
        (g (n+1))) ∧
    (∃ L : ℕ, ∀ k≥L,
      (∀ i : ℕ, i<2^k → f (2^k+i)=f (2^k)+f i) ∧
      (f (2^k):ℤ)=2*(f (2^k-1):ℤ)-chi+1 ∧
      (∀ i : ℕ, i<2^k → a (blockIndex k s+i)=a (blockIndex k s)+f i) ∧
      (a (blockIndex k s):ℤ)=2*(a (blockIndex k s-1):ℤ)-chi+1) ∧
    ∃ w i : ℕ, IsGreatest
      {z : ℕ | (∀ j : ℕ, f j≠z) ∧ ∀ j k : ℕ, j<k → f j+z≠2*f k} w ∧
      f i<w ∧ ∀ m : ℕ, a m≠f i)

namespace Rolnick

def dig (n : ℕ) : Bool :=
  if n=0 then true else decide (n%3<2) && dig (n/3)
termination_by n
decreasing_by omega

def enc (n : ℕ) : ℕ :=
  if n=0 then 0 else 3*enc (n/2)+n%2
termination_by n
decreasing_by omega

theorem dig_zero : dig 0=true := by rw [dig];decide
theorem enc_zero : enc 0=0 := by rw [enc];decide

theorem dig_split (n : ℕ) : dig n=true ↔ n%3<2 ∧ dig (n/3)=true := by
  by_cases z:n=0
  · subst n;simp [dig_zero]
  · conv_lhs => rw [dig,if_neg z]
    simp

theorem dig_append (n r : ℕ) (hr : r<3) : dig (3*n+r)=true ↔ r<2 ∧ dig n=true := by
  rw [dig_split,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mul_add_div (by decide : 0<3),Nat.div_eq_of_lt hr,Nat.add_zero]

theorem enc_append (n r : ℕ) (hr : r<2) : enc (2*n+r)=3*enc n+r := by
  by_cases z : 2*n+r=0
  · have n0 : n=0 := by omega
    have r0 : r=0 := by omega
    simp [n0,r0,enc_zero]
  · conv_lhs => rw [enc,if_neg z,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mul_add_div (by decide : 0<2),Nat.div_eq_of_lt hr,Nat.add_zero]

theorem enc_dig (n : ℕ) : dig (enc n)=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z:n=0
    · subst n;rw [enc_zero,dig_zero]
    · have part:=Nat.div_add_mod n 2
      have hr:=Nat.mod_lt n (by decide : 0<2)
      conv_lhs => arg 1;arg 1;rw [←part]
      rw [enc_append _ _ hr,dig_append _ _ (by omega)]
      exact ⟨hr,ih _ (by omega)⟩

theorem enc_surj (n : ℕ) (hd : dig n=true) : ∃j,enc j=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z:n=0
    · exact ⟨0,enc_zero.trans z.symm⟩
    · obtain ⟨hr,hq⟩:= (dig_split n).mp hd
      obtain ⟨j,eq⟩:=ih (n/3) (by omega) hq
      exact ⟨2*j+n%3,by rw [enc_append _ _ hr,eq];exact Nat.div_add_mod n 3⟩

theorem enc_lt : StrictMono enc := by
  apply strictMono_nat_of_lt_succ;intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have part:=Nat.div_add_mod n 2
    have hr:=Nat.mod_lt n (by decide : 0<2)
    by_cases even : n%2=0
    · have p0 : n=2*(n/2)+0 := by omega
      have p1 : n+1=2*(n/2)+1 := by omega
      conv_lhs => rw [p0,enc_append _ _ (by decide)]
      conv_rhs => rw [p1,enc_append _ _ (by decide)]
      omega
    · have p0 : n=2*(n/2)+1 := by omega
      have p1 : n+1=2*(n/2+1)+0 := by omega
      have lt:=ih (n/2) (by omega)
      conv_lhs => rw [p0,enc_append _ _ (by decide)]
      conv_rhs => rw [p1,enc_append _ _ (by decide)]
      omega

theorem tern_cover (n : ℕ) : ∃ u v, dig u=true ∧ dig v=true ∧ u≤v ∧ u+n=2*v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z:n=0
    · exact ⟨0,0,dig_zero,dig_zero,by omega,by omega⟩
    obtain ⟨u,v,ux,vx,uv,eq⟩:=ih (n/3) (by omega)
    have parts:=Nat.div_add_mod n 3
    have rm:=Nat.mod_lt n (by decide : 0<3)
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h0|h1|h2
    · exact ⟨3*u+0,3*v+0,(dig_append _ _ (by decide)).mpr ⟨by decide,ux⟩,
        (dig_append _ _ (by decide)).mpr ⟨by decide,vx⟩,by omega,by omega⟩
    · exact ⟨3*u+1,3*v+1,(dig_append _ _ (by decide)).mpr ⟨by decide,ux⟩,
        (dig_append _ _ (by decide)).mpr ⟨by decide,vx⟩,by omega,by omega⟩
    · exact ⟨3*u+0,3*v+1,(dig_append _ _ (by decide)).mpr ⟨by decide,ux⟩,
        (dig_append _ _ (by decide)).mpr ⟨by decide,vx⟩,by omega,by omega⟩

theorem tern_free (z x y : ℕ) (xy : x≤y) (yz : y≤z) (hx : dig x=true) (hy : dig y=true)
    (hz : dig z=true) (eq : x+z=2*y) : x=y := by
  induction z using Nat.strong_induction_on generalizing x y with
  | h z ih =>
    by_cases zero:z=0
    · omega
    have ax:= (dig_split _).mp hx
    have ay:= (dig_split _).mp hy
    have az:= (dig_split _).mp hz
    have ex:=Nat.div_add_mod x 3;have ey:=Nat.div_add_mod y 3;have ez:=Nat.div_add_mod z 3
    have low : x%3=y%3 ∧ z%3=y%3 := by
      have mod:=congrArg (fun n : ℕ => n%3) eq
      change (x+z)%3=(2*y)%3 at mod
      rw [Nat.add_mod,Nat.mul_mod] at mod
      rcases (show x%3=0 ∨ x%3=1 by omega) with s|s <;>
        rcases (show y%3=0 ∨ y%3=1 by omega) with t|t <;>
        rcases (show z%3=0 ∨ z%3=1 by omega) with u|u <;> simp_all
    have qeq : x/3+z/3=2*(y/3) := by omega
    have high:=ih (z/3) (by omega) (x/3) (y/3) (Nat.div_le_div_right xy) (Nat.div_le_div_right yz) ax.2 ay.2 az.2 qeq
    omega

end Rolnick
namespace Rolnick

theorem enc_block (k i : ℕ) (bound : i<2^k) : enc (2^k+i)=3^k+enc i := by
  induction k generalizing i with
  | zero =>
    have hi : i=0 := by simpa using bound
    subst i;simp [enc]
  | succ k ih =>
    have part:=Nat.div_add_mod i 2;have lo:=Nat.mod_lt i (by decide : 0<2)
    rw [pow_succ] at bound
    have eq : 2^(k+1)+i=2*(2^k+i/2)+i%2 := by rw [pow_succ];omega
    rw [eq,enc_append _ _ lo,ih _ (by omega),pow_succ]
    conv_rhs => arg 2;arg 1;rw [←part]
    rw [enc_append _ _ lo];ring

theorem enc_last (k : ℕ) : 2*enc (2^k-1)+1=3^k := by
  induction k with
  | zero => simp [enc_zero]
  | succ k ih =>
    have pos : 0<2^k := pow_pos (by decide) _
    have eq : 2^(k+1)-1=2*(2^k-1)+1 := by rw [pow_succ];omega
    rw [eq,enc_append _ _ (by decide),pow_succ];omega

theorem twice_out (n : ℕ) (pos : 0<n) (hn : dig n=true) : dig (2*n)=false := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨low,high⟩:=(dig_split _).mp hn
    have part:=Nat.div_add_mod n 3
    by_contra h
    have good : dig (2*n)=true := by cases hh : dig (2*n) <;> simp_all
    have hd:=(dig_split _).mp good
    by_cases z:n%3=0
    · have e : 2*n=3*(2*(n/3))+0 := by omega
      have h' := (dig_append _ _ (by decide : 0<3)).mp (e ▸ good)
      have no := ih (n/3) (by omega) (by omega) high
      simp [no] at h'
    · have e : 2*n=3*(2*(n/3))+2 := by omega
      have h' := (dig_append _ _ (by decide : 2<3)).mp (e ▸ good)
      omega

end Rolnick
namespace Rolnick

def F : List ℕ := [0,1,3,4,19,20,22,23,28,29,31,32,47,48,50,51]
def G : List ℕ := [0,1,4,5,19,20,22,23,28,29,31,32,47,48,50]
def fd (i : ℕ) := F.getD i 0
def gd (i : ℕ) := G.getD i 0

def coreSet (n : ℕ) : Prop := dig (n/84)=true ∧ n%84∈F
def newSet (n : ℕ) : Prop := dig (n/84)=true ∧ n%84∈(if n<84 then G else F)

theorem low_free : ∀a∈F, ∀b∈F, ∀c∈F, (a+c)%84=(2*b)%84 → a=b ∧ b=c := by decide +kernel
theorem low_fill : ∀r:Fin 84, r.val∉F → ∃a∈F, ∃b∈F, a<b ∧ (2*b=a+r.val ∨ 2*b=a+r.val+84) := by decide +kernel
theorem low_new : ∀a∈G, a∉F → a=5 := by decide
theorem low_lost : ∀a∈F, a∉G → a=3 ∨ a=51 := by decide
theorem low_five : ∀b∈F, ∀z∈F,(5+z)%84=(2*b)%84 → 5+z=2*b := by decide
theorem fbound : ∀a∈F,a<84 := by decide
theorem gbound : ∀a∈G,a<84 := by decide

theorem core_mk (u r : ℕ) (hu : dig u=true) (hr : r∈F) : coreSet (84*u+r) := by
  have lt:=fbound _ hr
  simp [coreSet,Nat.mul_add_div (by decide : 0<84),Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,hu,hr]

theorem core_free {x y z : ℕ} (hx : coreSet x) (hy : coreSet y) (hz : coreSet z)
    (xy : x<y) (yz : y<z) : x+z≠2*y := by
  intro eq
  have ringmod := congrArg (fun n : ℕ => n%84) eq
  change (x+z)%84=(2*y)%84 at ringmod
  rw [Nat.add_mod,Nat.mul_mod] at ringmod
  obtain ⟨lx,lz⟩ := low_free _ hx.2 _ hy.2 _ hz.2 ringmod
  have eqh : x/84+z/84=2*(y/84) := by omega
  have hi:=tern_free _ _ _ (Nat.div_le_div_right (le_of_lt xy)) (Nat.div_le_div_right (le_of_lt yz)) hx.1 hy.1 hz.1 eqh
  omega

theorem core_cover (n : ℕ) (large : 84≤n) (outside : ¬coreSet n) :
    ∃x y,coreSet x ∧ coreSet y ∧ x<y ∧ x+n=2*y := by
  let r:=n%84;let t:=n/84
  have part : 84*t+r=n := Nat.div_add_mod _ _
  have bound : r<84 := Nat.mod_lt _ (by decide)
  by_cases good : r∈F
  · obtain ⟨u,v,hu,hv,le,eq⟩:=tern_cover t
    have ne : u≠v := by
      intro h;subst v;have ut : u=t := by omega
      exact outside ⟨by change dig t=true;rw [←ut];exact hu,good⟩
    exact ⟨84*u+r,84*v+r,core_mk _ _ hu good,core_mk _ _ hv good,by omega,by omega⟩
  · obtain ⟨a,af,b,bf,lt,e⟩:=low_fill ⟨r,bound⟩ good
    change 2*b=a+r ∨ 2*b=a+r+84 at e
    rcases e with eq|eq
    · obtain ⟨u,v,hu,hv,le,high⟩:=tern_cover t
      exact ⟨84*u+a,84*v+b,core_mk _ _ hu af,core_mk _ _ hv bf,by omega,by omega⟩
    · obtain ⟨u,v,hu,hv,le,high⟩:=tern_cover (t-1)
      have pos : 1≤t := by dsimp [t];omega
      exact ⟨84*u+a,84*v+b,core_mk _ _ hu af,core_mk _ _ hv bf,by omega,by omega⟩

end Rolnick
namespace Rolnick
def lite (changed : Bool) (n : ℕ) : Bool :=
  [0,1,3,4,9].contains (n/84) && (if changed && n<84 then G else F).contains (n%84)

theorem small_digit (n : ℕ) (h : n≤8) : dig n=[0,1,3,4,9].contains n := by
  interval_cases n <;> simp [dig]

theorem small_core {n : ℕ} (h : n≤700) : lite false n=true ↔ coreSet n := by
  have hn := small_digit (n/84) (by omega)
  simp [lite,coreSet,hn]
theorem small_new {n : ℕ} (h : n≤700) : lite true n=true ↔ newSet n := by
  have hn := small_digit (n/84) (by omega)
  simp [lite,newSet,hn]

def witnesses : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 104, 103, 104, 103, 0, 0, 112, 0, 0, 107, 50, 87, 48, 47, 48, 47, 50, 87, 48, 47, 48, 47, 84, 0, 0, 131, 0, 0, 32, 31, 32, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 48, 47, 48, 47, 50, 5, 4, 5, 4, 1],
   [0, 1, 0, 5, 4, 1, 0, 1, 0, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 28, 29, 28, 31, 32, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 47, 48, 47, 50, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19],
   [0, 0, 252, 0, 0, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 0, 271, 0, 0, 272, 271, 272, 271, 0, 0, 280, 0, 0, 275, 256, 255, 256, 253, 252, 253, 252, 255, 256, 253, 252, 253, 252, 0, 0, 299, 0, 0, 256, 255, 256, 253, 252, 253, 252, 255, 256, 253, 252, 253, 252, 281, 280, 281, 280, 283, 284, 275, 274, 275, 272, 271, 272, 271, 274, 275, 272, 271, 272, 271],
   [0, 0, 336, 0, 0, 337, 256, 255, 256, 253, 252, 253, 252, 255, 256, 253, 252, 253, 252, 0, 0, 355, 0, 0, 356, 355, 356, 355, 0, 0, 364, 0, 0, 135, 134, 135, 132, 131, 132, 131, 134, 135, 132, 131, 132, 131, 336, 0, 0, 383, 0, 0, 116, 115, 116, 113, 112, 113, 112, 115, 116, 107, 106, 107, 104, 103, 104, 103, 106, 107, 104, 103, 104, 103, 132, 131, 132, 131, 134, 135, 88, 87, 88, 85],
   [84, 85, 84, 87, 88, 85, 84, 85, 84, 113, 112, 113, 112, 115, 116, 107, 106, 107, 104, 103, 104, 103, 106, 107, 104, 103, 104, 103, 112, 113, 112, 115, 116, 107, 50, 87, 48, 47, 48, 47, 50, 87, 48, 47, 48, 47, 84, 131, 132, 131, 134, 135, 32, 31, 32, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 48, 47, 48, 47, 50, 5, 4, 5, 4, 1],
   [0, 1, 0, 5, 4, 1, 0, 1, 0, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 28, 29, 28, 31, 32, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 47, 48, 47, 50, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19],
   [84, 85, 84, 87, 88, 5, 4, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 103, 104, 103, 106, 107, 104, 103, 104, 103, 112, 113, 112, 115, 116, 107, 50, 87, 48, 47, 48, 47, 50, 87, 48, 47, 48, 47, 84, 131, 132, 131, 134, 135, 32, 31, 32, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 48, 47, 48, 47, 50, 5, 4, 5, 4, 1],
   [0, 1, 0, 5, 4, 1, 0, 1, 0, 29, 28, 29, 28, 31, 32, 23, 22, 23, 20, 19, 20, 19, 22, 23, 20, 19, 20, 19, 28]]
def wx (n : ℕ) := (witnesses.getD (n/84) []).getD (n%84) 0

theorem bounded_cover : ∀ z : Fin 701, 102<z.val → lite true z.val=false →
    let x:=wx z.val;let y:=(x+z.val)/2
    x<y ∧ x+z.val=2*y ∧ lite true x=true ∧ lite true y=true := by decide +kernel

theorem small_new_free : ∀a∈G,∀b∈G,a<b → lite true (2*b-a)=false := by decide +kernel

theorem core_small_cover : ∀z:Fin 84,18<z.val → z.val∉F → ∃a∈F,∃b∈F,a<b ∧ a+z.val=2*b := by decide +kernel

def repairs : List (ℕ×ℕ×ℕ×ℕ×ℕ×ℕ) :=
  [(0,0,3,0,1,5),
   (0,0,51,0,28,107),
   (0,1,3,0,0,1),
   (0,1,51,0,19,87),
   (0,3,3,0,4,5),
   (0,3,51,0,1,47),
   (0,4,3,0,3,1),
   (0,4,51,0,22,87),
   (0,19,3,0,20,5),
   (0,19,51,0,3,19),
   (0,20,3,0,19,1),
   (0,20,51,0,4,19),
   (0,22,3,0,23,5),
   (0,22,51,0,20,47),
   (0,23,3,0,22,1),
   (0,23,51,0,0,5),
   (0,28,3,0,29,5),
   (0,28,51,0,3,1),
   (0,29,3,0,28,1),
   (0,29,51,0,4,1),
   (0,31,3,0,32,5),
   (0,31,51,0,20,29),
   (0,32,3,0,31,1),
   (0,32,51,0,22,31),
   (0,47,3,0,48,5),
   (0,47,51,0,22,1),
   (0,48,3,0,47,1),
   (0,48,51,0,23,1),
   (0,50,3,0,51,5),
   (0,50,51,0,48,47),
   (0,51,3,0,50,1),
   (0,51,51,0,28,5),
   (1,0,3,1,1,5),
   (1,0,51,1,28,107),
   (1,1,3,1,0,1),
   (1,1,51,1,19,87),
   (1,3,3,1,4,5),
   (1,3,51,1,1,47),
   (1,4,3,1,3,1),
   (1,4,51,1,22,87),
   (1,19,3,1,20,5),
   (1,19,51,1,3,19),
   (1,20,3,1,19,1),
   (1,20,51,1,4,19),
   (1,22,3,1,23,5),
   (1,22,51,1,20,47),
   (1,23,3,1,22,1),
   (1,23,51,1,0,5),
   (1,28,3,1,29,5),
   (1,28,51,1,3,1),
   (1,29,3,1,28,1),
   (1,29,51,1,4,1),
   (1,31,3,1,32,5),
   (1,31,51,1,20,29),
   (1,32,3,1,31,1),
   (1,32,51,1,22,31),
   (1,47,3,1,48,5),
   (1,47,51,1,22,1),
   (1,48,3,1,47,1),
   (1,48,51,1,23,1),
   (1,50,3,1,51,5),
   (1,50,51,1,48,47),
   (1,51,3,1,50,1),
   (1,51,51,1,28,5)]

theorem repair_cases : ∀i:Fin 2,∀f∈F,∀a∈[3,51],
    ∃w∈repairs, w.1=i.val ∧ w.2.1=f ∧ w.2.2.1=a ∧
      (let v:=w.2.2.2.1;let h:=w.2.2.2.2.1;let x:=w.2.2.2.2.2
       v<2 ∧ h∈F ∧ x≤107 ∧ lite true x=true ∧ 2*(84*v+h)+a=x+2*(84*i.val+f)) := by decide +kernel
end Rolnick
namespace Rolnick

theorem same_big {n : ℕ} (large : 84≤n) : newSet n ↔ coreSet n := by
  simp [coreSet,newSet,show ¬n<84 by omega]
theorem core_low {n : ℕ} (lo : n<84) : coreSet n ↔ n∈F := by
  simp [coreSet,Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo,dig_zero]
theorem new_low {n : ℕ} (lo : n<84) : newSet n ↔ n∈G := by
  simp [newSet,lo,Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo,dig_zero]

theorem new_free {x y z : ℕ} (hx : newSet x) (hy : newSet y) (hz : newSet z)
    (xy : x<y) (yz : y<z) : x+z≠2*y := by
  intro eq
  by_cases lo : y<84
  · have a:=(new_low (by omega)).mp hx
    have b:=(new_low lo).mp hy
    have no:=small_new_free _ a _ b xy
    have c:=(small_new (by omega)).mpr hz
    rw [show 2*y-x=z by omega,c] at no
    contradiction
  · have b:=(same_big (by omega)).mp hy
    have c:=(same_big (by omega)).mp hz
    by_cases a : coreSet x
    · exact core_free a b c xy yz eq
    · have xl : x<84 := by by_contra! big;exact a ((same_big big).mp hx)
      have five:=low_new _ ((new_low xl).mp hx) (fun hf => a ((core_low xl).mpr hf))
      subst x
      have ringmod:=congrArg (fun n : ℕ => n%84) eq
      change (5+z)%84=(2*y)%84 at ringmod
      rw [Nat.add_mod,Nat.mul_mod] at ringmod
      have noCarry:=low_five _ b.2 _ c.2 ringmod
      have high : z/84=2*(y/84) := by omega
      have no := twice_out _ (by omega : 0<y/84) b.1
      rw [←high,c.1] at no
      contradiction

theorem core_cover_all (n : ℕ) (large : 18<n) (out : ¬coreSet n) :
    ∃x y,coreSet x ∧ coreSet y ∧ x<y ∧ x+n=2*y := by
  by_cases big : 84≤n
  · exact core_cover _ big out
  · have lo : n<84 := by omega
    obtain ⟨a,af,b,bf,lt,eq⟩:=core_small_cover ⟨n,lo⟩ large (fun hf => out ((core_low lo).mpr hf))
    exact ⟨a,b,(core_low (fbound _ af)).mpr af,(core_low (fbound _ bf)).mpr bf,lt,eq⟩

theorem new_cover_all (n : ℕ) (large : 102<n) (out : ¬newSet n) :
    ∃x y,newSet x ∧ newSet y ∧ x<y ∧ x+n=2*y := by
  by_cases bound : n≤700
  · have no : lite true n=false := by
      cases hh : lite true n
      · rfl
      · exact (out ((small_new bound).mp hh)).elim
    obtain ⟨lt,eq,ax,bx⟩:=bounded_cover ⟨n,by omega⟩ large no
    change wx n<(wx n+n)/2 at lt
    change wx n+n=2*((wx n+n)/2) at eq
    change lite true (wx n)=true at ax
    change lite true ((wx n+n)/2)=true at bx
    exact ⟨_,_,(small_new (by omega)).mp ax,(small_new (by omega)).mp bx,lt,eq⟩
  · obtain ⟨a,b,ha,hb,lt,eq⟩:=core_cover n (by omega) (fun h => out ((same_big (by omega)).mpr h))
    have big : 84≤b := by omega
    by_cases keep : newSet a
    · exact ⟨a,b,keep,(same_big big).mpr hb,lt,eq⟩
    · have al : a<84 := by by_contra! high;exact keep ((same_big high).mpr ha)
      have lost:=low_lost _ ((core_low al).mp ha) (fun hg => keep ((new_low al).mpr hg))
      have aa : a∈[3,51] := by rcases lost with e|e <;> simp [e]
      have top:=(dig_split _).mp hb.1
      obtain ⟨w,_,_,_,_,wv,wh,wxBound,wxGood,repair⟩:=repair_cases ⟨(b/84)%3,top.1⟩ _ hb.2 _ aa
      let v:=w.2.2.2.1
      let h:=w.2.2.2.2.1
      let x:=w.2.2.2.2.2
      change v<2 at wv
      change h∈F at wh
      change x≤107 at wxBound
      change lite true x=true at wxGood
      change 2*(84*v+h)+a=x+2*(84*((b/84)%3)+b%84) at repair
      have newDig:=(dig_append (b/84/3) v (by omega)).mpr ⟨wv,top.2⟩
      have rebuilt:=core_mk _ _ newDig wh
      have pa:=Nat.div_add_mod b 84
      have pb:=Nat.div_add_mod (b/84) 3
      have lowBound:=fbound _ wh
      exact ⟨x,_,(small_new (by omega)).mp wxGood,(same_big (by omega)).mpr rebuilt,by omega,by omega⟩

end Rolnick
namespace Rolnick

def f (n : ℕ) := 84*enc (n/16)+fd (n%16)
def a (n : ℕ) := if n<15 then gd n else f (n+1)

theorem fd_mem : ∀i : Fin 16, fd i∈F := by decide
theorem gd_mem : ∀i : Fin 15, gd i∈G := by decide
theorem fd_onto : ∀r∈F, ∃i : Fin 16, fd i=r := by decide
theorem gd_onto : ∀r∈G, ∃i : Fin 15, gd i=r := by decide
theorem fd_lt : ∀i j : Fin 16, i<j → fd i<fd j := by decide
theorem gd_lt : ∀i j : Fin 15, i<j → gd i<gd j := by decide

theorem f_index (u i : ℕ) (hi : i<16) : f (16*u+i)=84*enc u+fd i := by
  simp [f,Nat.mul_add_div (by decide : 0<16),Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

theorem f_core (n : ℕ) : coreSet (f n) :=
  core_mk _ _ (enc_dig _) (fd_mem ⟨n%16,by omega⟩)
theorem f_onto (z : ℕ) (hz : coreSet z) : ∃n,f n=z := by
  obtain ⟨u,eu⟩:=enc_surj _ hz.1
  obtain ⟨i,ei⟩:=fd_onto _ hz.2
  exact ⟨16*u+i.val,by rw [f_index _ _ i.isLt,eu,ei];exact Nat.div_add_mod _ _⟩

theorem f_incr : StrictMono f := by
  intro n m lt
  by_cases same : n/16=m/16
  · have low := fd_lt ⟨n%16,by omega⟩ ⟨m%16,by omega⟩ (by change n%16<m%16;omega)
    change fd (n%16)<fd (m%16) at low
    simp only [f,same];omega
  · have high:=enc_lt (show n/16<m/16 by omega)
    have low:=fbound _ (fd_mem ⟨n%16,by omega⟩)
    change fd (n%16)<84 at low
    simp only [f];omega

theorem f_big {n : ℕ} (hn : 16≤n) : 84≤f n := by
  have high:=enc_lt (show 0<n/16 by omega)
  rw [enc_zero] at high
  simp only [f];omega
theorem f_small {n : ℕ} (hn : n<16) : f n=fd n := by
  simp [f,Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn,enc_zero]

theorem a_new (n : ℕ) : newSet (a n) := by
  by_cases lo : n<15
  · rw [a,if_pos lo]
    have gm:=gd_mem ⟨n,lo⟩
    exact (new_low (gbound _ gm)).mpr gm
  · rw [a,if_neg lo]
    exact (same_big (f_big (by omega))).mpr (f_core _)

theorem a_onto (z : ℕ) (hz : newSet z) : ∃n,a n=z := by
  by_cases lo : z<84
  · obtain ⟨i,ei⟩:=gd_onto _ ((new_low lo).mp hz)
    exact ⟨i.val,by rw [a,if_pos i.isLt];exact ei⟩
  · obtain ⟨i,ei⟩:=f_onto _ ((same_big (by omega)).mp hz)
    have rank : 16 ≤ i := by
      by_contra! sm
      rw [f_small sm] at ei
      have h:=fbound _ (fd_mem ⟨i,sm⟩)
      change fd i<84 at h
      omega
    exact ⟨i-1,by rw [a,if_neg (by omega),show i-1+1=i by omega];exact ei⟩

theorem a_incr : StrictMono a := by
  intro n m lt
  by_cases ml : m<15
  · have nl : n<15 := by omega
    simpa only [a,if_pos nl,if_pos ml] using gd_lt ⟨n,nl⟩ ⟨m,ml⟩ lt
  · by_cases nl : n<15
    · have low:=gbound _ (gd_mem ⟨n,nl⟩)
      change gd n<84 at low
      have high:=f_big (n:=m+1) (by omega)
      simp only [a,if_neg ml,if_pos nl];omega
    · simpa only [a,if_neg ml,if_neg nl] using f_incr (show n+1<m+1 by omega)

theorem f_zero : f 0=0 := by rw [f_small (by decide)];rfl
theorem a_zero : a 0=0 := by rfl
end Rolnick
namespace Rolnick

theorem f_split (l i : ℕ) (bound : i<16*2^l) : f (16*2^l+i)=84*3^l+f i := by
  have de:=Nat.div_add_mod i 16
  have e : 16*2^l+i=16*(2^l+i/16)+i%16 := by omega
  rw [e,f_index _ _ (by omega),enc_block _ _ (by omega)]
  simp only [f];ring

theorem f_first (l : ℕ) : f (16*2^l)=84*3^l := by
  have pos : 0<2^l := pow_pos (by decide) _
  simpa [f_zero] using f_split l 0 (by omega)
theorem f_last (l : ℕ) : f (16*2^l-1)=84*enc (2^l-1)+51 := by
  have pos : 0<2^l := pow_pos (by decide) _
  rw [show 16*2^l-1=16*(2^l-1)+15 by omega,f_index _ _ (by decide)]
  rfl

theorem shift_one (k : ℕ) : blockIndex k 1=2^k-1 := by
  have pos : 0<(2:ℕ)^k := pow_pos (by decide) _
  have power : ((2^k:ℕ):ℤ)=(2:ℤ)^k := by simp
  unfold blockIndex
  omega

theorem blocks (k : ℕ) (large : 5≤k) :
    (∀ i : ℕ, i<2^k → f (2^k+i)=f (2^k)+f i) ∧
    (f (2^k):ℤ)=2*(f (2^k-1):ℤ)-19+1 ∧
    (∀ i : ℕ, i<2^k → a (blockIndex k 1+i)=a (blockIndex k 1)+f i) ∧
    (a (blockIndex k 1):ℤ)=2*(a (blockIndex k 1-1):ℤ)-19+1 := by
  let l:=k-4
  have ek : k=4+l := by dsimp [l];omega
  have e : 2^k=16*2^l := by rw [ek,pow_add];rfl
  have pl : 0<2^l := pow_pos (by decide) _
  have high : 32≤2^k := calc
    32 = 2^5 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) large
  have top := f_first l
  have lastv := f_last l
  have ident:=enc_last l
  have recurrence : (f (2^k):ℤ)=2*(f (2^k-1):ℤ)-19+1 := by rw [e,top,lastv];omega
  have block : ∀ i : ℕ, i<2^k → f (2^k+i)=f (2^k)+f i := by
    intro i hi
    rw [e,top]
    exact f_split _ _ (by omega)
  refine ⟨block,recurrence,?_,?_⟩
  · intro i hi
    rw [shift_one,a,if_neg (by omega),a,if_neg (by omega),
      show 2^k-1+i+1=2^k+i by omega,show 2^k-1+1=2^k by omega]
    exact block _ hi
  · rw [shift_one,a,if_neg (by omega),a,if_neg (by omega),
      show 2^k-1+1=2^k by omega,show 2^k-1-1+1=2^k-1 by omega]
    exact recurrence

end Rolnick
namespace Rolnick

theorem greedy_enum (g : ℕ→ℕ) (P : ℕ→Prop) (B : ℕ) (base : g 0=0)
    (mono : StrictMono g) (mem : ∀ i,P (g i)) (onto : ∀ z,P z → ∃i,g i=z)
    (free : ∀{x y z},P x → P y → P z → x<y → y<z → x+z≠2*y)
    (cover : ∀ z,B<z → ¬P z → ∃x y,P x ∧ P y ∧ x<y ∧ x+z=2*y) :
    g 0=0 ∧ StrictMono g ∧
    (∀ i j k : ℕ,i<j → j<k → g i+g k≠2*g j) ∧
    ∃ N : ℕ, ∀ n≥N, IsLeast
      {z : ℕ | g n<z ∧ ∀ i j : ℕ, i<j → j≤n → g i+z≠2*g j} (g (n+1)) := by
  have ap : ∀ i j k : ℕ,i<j → j<k → g i+g k≠2*g j :=
    fun _ _ _ ij jk => free (mem _) (mem _) (mem _) (mono ij) (mono jk)
  refine ⟨base,mono,ap,B,?_⟩
  intro n hn
  refine ⟨⟨mono (Nat.lt_succ_self _),fun i j ij jn => ap i j (n+1) ij (by omega)⟩,?_⟩
  intro z hz
  change g n<z ∧ _ at hz
  by_contra! less
  have out : ¬P z := by
    intro memz
    obtain ⟨j,rfl⟩:=onto _ memz
    have nj:=mono.lt_iff_lt.mp hz.1
    have jn:=mono.lt_iff_lt.mp less
    omega
  have gn : n≤g n := mono.id_le n
  obtain ⟨x,y,hx,hy,lt,eq⟩:=cover _ (by omega) out
  obtain ⟨i,rfl⟩:=onto _ hx
  obtain ⟨j,rfl⟩:=onto _ hy
  have jl : j<n+1 := mono.lt_iff_lt.mp (by omega)
  exact hz.2 _ _ (mono.lt_iff_lt.mp lt) (by omega) eq

theorem omitted18 : IsGreatest
    {z : ℕ | (∀ j : ℕ, f j≠z) ∧ ∀ j k : ℕ, j<k → f j+z≠2*f k} 18 := by
  have no : 18∉F := by decide
  have nocover : ∀x∈F,∀y∈F,x<y → x+18≠2*y := by decide
  constructor
  · constructor
    · intro j eq
      have h:=f_core j
      rw [eq] at h
      exact no ((core_low (by decide)).mp h)
    · intro j k lt eq
      have fk:=f_incr lt
      have jlow:=(core_low (by omega)).mp (f_core j)
      have klow:=(core_low (by omega)).mp (f_core k)
      exact nocover _ jlow _ klow fk eq
  · intro z hz
    change (∀ j : ℕ, f j≠z) ∧ _ at hz
    by_contra! large
    have out : ¬coreSet z := by intro h;obtain ⟨j,e⟩:=f_onto _ h;exact hz.1 j e
    obtain ⟨x,y,hx,hy,lt,eq⟩:=core_cover_all z large out
    obtain ⟨i,rfl⟩:=f_onto _ hx
    obtain ⟨j,rfl⟩:=f_onto _ hy
    exact hz.2 _ _ (f_incr.lt_iff_lt.mp lt) eq

theorem missing_three : f 2=3 ∧ ∀m,a m≠3 := by
  refine ⟨by rw [f_small (by decide)];rfl,?_⟩
  intro m eq
  have h:=a_new m
  rw [eq] at h
  exact (by decide : 3∉G) ((new_low (by decide)).mp h)
end Rolnick
theorem result :
  ∃ (a f : ℕ → ℕ) (s chi : ℤ),
    (∀ g : ℕ → ℕ, g=a ∨ g=f →
      g 0=0 ∧ StrictMono g ∧
      (∀ i j k : ℕ, i<j → j<k → g i+g k≠2*g j) ∧
      ∃ N : ℕ, ∀ n≥N, IsLeast
        {z : ℕ | g n<z ∧ ∀ i j : ℕ, i<j → j≤n → g i+z≠2*g j}
        (g (n+1))) ∧
    (∃ L : ℕ, ∀ k≥L,
      (∀ i : ℕ, i<2^k → f (2^k+i)=f (2^k)+f i) ∧
      (f (2^k):ℤ)=2*(f (2^k-1):ℤ)-chi+1 ∧
      (∀ i : ℕ, i<2^k → a (blockIndex k s+i)=a (blockIndex k s)+f i) ∧
      (a (blockIndex k s):ℤ)=2*(a (blockIndex k s-1):ℤ)-chi+1) ∧
    ∃ w i : ℕ, IsGreatest
      {z : ℕ | (∀ j : ℕ, f j≠z) ∧ ∀ j k : ℕ, j<k → f j+z≠2*f k} w ∧
      f i<w ∧ ∀ m : ℕ, a m≠f i
:= by
  refine ⟨Rolnick.a,Rolnick.f,1,19,?_,⟨5,Rolnick.blocks⟩,18,2,Rolnick.omitted18,?_,?_⟩
  · intro g choice
    rcases choice with rfl|rfl
    · exact Rolnick.greedy_enum _ _ 102 Rolnick.a_zero Rolnick.a_incr Rolnick.a_new Rolnick.a_onto Rolnick.new_free Rolnick.new_cover_all
    · exact Rolnick.greedy_enum _ _ 18 Rolnick.f_zero Rolnick.f_incr Rolnick.f_core Rolnick.f_onto Rolnick.core_free Rolnick.core_cover_all
  · rw [Rolnick.missing_three.1];decide
  · rw [Rolnick.missing_three.1];exact Rolnick.missing_three.2

#print axioms result
