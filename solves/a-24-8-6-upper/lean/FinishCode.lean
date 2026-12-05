import Projected
import Frames
import PortableBounds
namespace Geometry
open Finset Cert23 Local23
theorem residual_bound {C : Finset Block} {p : P} (hw : ∀ b∈C,b.card=6)
    (hd : ∀ b∈C,∀ c∈C,b≠c → (b∩c).card≤2) (hc : (C.filter (p∈·)).card=23) : C.card ≤ 88 := by
  obtain ⟨e,w,sw,frame⟩ := pinned hw hd hc
  let T := C.filter (fun b => p∉b)
  let F := T.image (fun b => mask (project e b))
  have cnt : F.card=T.card := by
    apply card_image_of_injOn
    intro b hb c hh eq
    exact safe_inj e (mem_filter.mp hb).2 (mem_filter.mp hh).2 eq
  have pack (x : B) (hx : x∈F) (y : B) (hy : y∈F) (ne : x≠y) : (x &&& y).cpop ≤ 2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (meet_cap e a b).trans (hd a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (fun h => ne (h ▸ rfl)))
  have applyBound (v : B) (k : I) (eq : w=v.rotateRight k.val)
      (bound : (∀ x∈F, x.cpop=6 ∧ ∀ j : I, (x &&& v.rotateRight j.val).cpop ≤ 2) → F.card ≤ 65) :
      F.card ≤ 65 := by
    apply bound; intro x hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨inC,np⟩ := mem_filter.mp hb
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [weight,pts_mask,project_size e b np,hw b inC]; rfl
    · intro j
      obtain ⟨l,hl⟩ := frame (j-k)
      rw [eq,cycle_add,sub_add_cancel] at hl
      rw [←hl]
      have lp := mem_filter.mp l.property
      exact (meet_cap e b l.val).trans (hd _ inC _ lp.1 (fun h => np (h ▸ lp.2)))
  have h : F.card≤65 := by
    rcases Bool.or_eq_true_iff.mp (classifyFull w sw) with h|h
    · obtain ⟨k,hk⟩ := frame17673 _ h
      exact applyBound 17673 k hk (fun ok => certified17673 F pack (fun x hx => ok17673 x (ok x hx).1 (ok x hx).2))
    · obtain ⟨k,hk⟩ := frame18513 _ h
      exact applyBound 18513 k hk (fun ok => certified18513 F pack (fun x hx => ok18513 x (ok x hx).1 (ok x hx).2))
  have sum := C.card_filter_add_card_filter_not (p∈·)
  change (C.filter (p∈·)).card+T.card=C.card at sum
  omega
theorem packing_bound (C : Finset Block) (hw : ∀ b∈C,b.card=6)
    (hd : ∀ b∈C,∀ c∈C,b≠c → (b∩c).card≤2) : C.card ≤ 88 := by
  by_contra! big
  apply (Nat.not_lt_of_ge (Pencil24.upper_of_degree23 C hw hd ?_)) big
  intro p hc
  have := residual_bound hw hd hc
  omega
theorem code_bound (C : Finset (Fin 24 → Bool))
    (hw : ∀ x∈C,(univ.filter (fun i => x i=true)).card=6)
    (hd : ∀ x∈C,∀ y∈C,x≠y → 8≤hammingDist x y) : C.card ≤ 88 := by
  have size : (C.image supp).card=C.card := card_image_of_injective _ supp_inj
  rw [←size]; apply packing_bound
  · intro b hb; obtain ⟨x,hx,rfl⟩ := mem_image.mp hb; exact hw x hx
  · intro b hb c hc ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb; obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    exact meet_bound (hw x hx) (hw y hy) (hd x hx y hy (fun h => ne (h ▸ rfl)))
#print axioms code_bound
end Geometry
