import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false

def detector {n : ℕ} (N : Fin n → Finset (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ u, 2 ≤ ((N u) ∩ S).card) ∧
    ∀ u v, u ≠ v → 2 ≤ ((N u \ N v) ∩ S).card ∨ 2 ≤ ((N v \ N u) ∩ S).card

theorem check_detector : detector (n := 7) (![{1,2},{0,2,3},{0,1,3,4},{1,2,4,5},{2,3,5,6},{3,4,6},{4,5}]) Finset.univ := by
  unfold detector
  decide

#check (show Prop from
  ¬ ∀ (n : ℕ) (N : Fin n → Finset (Fin n)),
    (∀ u, u ∉ N u ∧ (N u).card = 3) →
    (∀ u v, u ∈ N v ↔ v ∈ N u) →
    (∀ u v, Relation.ReflTransGen (fun x y => y ∈ N x) u v) →
    (∃ S, detector N S) → ∃ S, detector N S ∧ 21*S.card ≤ 20*n)
private def nbr (i : Fin 56) : Finset (Fin 56) :=
  (#[{31,33,53},{29,43,46},{28,40,43},{46,47,52},{44,49,51},{34,38,54},{42,51,53},{37,38,46},{28,35,48},{30,42,43},{38,44,45},{35,39,55},{34,41,42},{33,45,54},{41,48,52},{40,44,48},{32,47,51},{30,36,41},
  {28,32,54},{35,37,53},{30,39,45},{29,33,52},{31,36,37},{32,36,49},{34,50,55},{29,49,55},{31,40,50},{39,47,50},{2,8,18},{1,21,25},{9,17,20},{0,22,26},{16,18,23},{0,13,21},{5,12,24},{8,11,19},
  {17,22,23},{7,19,22},{5,7,10},{11,20,27},{2,15,26},{12,14,17},{6,9,12},{1,2,9},{4,10,15},{10,13,20},{1,3,7},{3,16,27},{8,14,15},{4,23,25},{24,26,27},{4,6,16},{3,14,21},{0,6,19},
  {5,13,18},{11,24,25}] : Array (Finset (Fin 56)))[i.val]!

private def depth (i : Fin 56) : ℕ :=
  (#[0,4,4,4,4,4,2,4,4,4,4,4,4,2,4,4,4,4,
  4,2,4,2,2,4,4,4,2,4,5,3,5,1,5,1,5,3,
  3,3,5,5,3,5,3,5,5,3,5,5,5,5,3,3,3,1,
  3,5] : Array (ℕ))[i.val]!

private def parent (i : Fin 56) : Fin 56 :=
  (#[0,29,40,52,51,54,53,37,35,42,45,35,42,33,52,40,51,36,
  54,53,45,33,31,36,50,29,31,50,2,21,17,0,23,0,24,19,
  22,22,7,27,26,17,6,2,15,13,7,27,15,23,26,6,21,0,
  13,24] : Array (Fin 56))[i.val]!

private def entries : Array ℕ := #[0,1877,10041072,41178154860,184412682099659,704430051665602414,2244403680137692392397,14193209213432877677800381,40769492016820136931912862651,127687239945614740416531705445314,560010998311005639170258238366246757,3402052446708292261018293707420474080187,16957103217509397935960938414748762556148674,43676998339086560703983599632747940477862909785,173605447210505369554010007152609247486472054425452,1023893388734026647287862469203890150365051534133757680,3855333657814408758033078165790169253334404957392599251915,11478725027226361968568928166856362691693018354418813484164844,
  52667599431118285088909184853351407525773452100828343589464983406,168868406509837942155917429274079661822824387327225111933033080118221,862610181607871740761603784457015556588420303049318612058556241530087269,4512055387178447029713785428752311784200939635634643165263703824070550706009,13601366683209124923759497188560265168633658550019443682685025421857759600794557,60839084524582982508318511364956002754361730593518516106923324039525312886347437804,339898593484491578299948778957752370222882096604421295594192179437655610723761824265978,1559447524507477058462190157050861763253146083841597137582335599245692523387172889588881237,6377340225743303126512179276030772450684019997421034220524866088315878095140420677487149254375,23785920513538745955219573496742071869360614699094387456224025697876261244220443185460776567830266,0,113,266361,16345825418,86259306918914,287385970235069437,845376698741715174389,6398828775776857783546312,
  21009548777863866711551833095,99373065414831216462360631046611,129581087320567008005950753466479605,771301172022342397929903291553220669899,8374433199632048277012982425855734357139919,19051027204904153099142726437116673931856208334,87784146629605536675621924257162894187413111050361,192023871017917341621143283101662473068350604719657074,194754215795292471221203128753588478636966458457260016079,3578751212974302585573600071025234601702072549191230176252925,14581701141742784678879598446300103312278147975106582780037009521,18037893908906485415351434918764042768443076792007895240564646589440,78526546321023453812716386575386738332870319536789991881502712633385416,1491607154449761408749326651577072996701207031674769676454514520769313707015,10307026695561531598283129845382706577156756765544634691818911287105474023456906,45295811491666474893919745141413571062546698337752553643079348167091092826877314048,109198627471017896002900491100265152892114221294834688339104957423069626315568482333134,584893693727025926883404768905022742331464740692483985211289450196061146186456999265927635,
  27072896035397579452386476113736678452808115862898641261797660704784915943726363469176001538,2538675016146120569805379207579229867370447792183454941720728614947289127562979245687440984838603]

private def endpoints (i j : Fin 56) : Fin 56 × Fin 56 :=
  let u := i.val % 28
  let w := (entries[j.val]! / 4096^u) % 4096
  (⟨(w/56)%56, Nat.mod_lt _ (by decide)⟩, ⟨w%56, Nat.mod_lt _ (by decide)⟩)

private def remaining (A : Finset (Fin 56)) (i j : Fin 56) := (A.erase i).erase j

private theorem cubic : ∀ u, u ∉ nbr u ∧ (nbr u).card = 3 := by decide +kernel
private theorem symmetric_edges : ∀ u v, u ∈ nbr v ↔ v ∈ nbr u := by decide +kernel

private theorem parent_step : ∀ u : Fin 56, u ≠ 0 →
    depth (parent u) < depth u ∧ parent u ∈ nbr u ∧ u ∈ nbr (parent u) := by
  decide +kernel

private theorem root_paths (u : Fin 56) :
    Relation.ReflTransGen (fun x y => y ∈ nbr x) 0 u ∧
    Relation.ReflTransGen (fun x y => y ∈ nbr x) u 0 := by
  by_cases hz : u = 0
  · subst u
    exact ⟨.refl,.refl⟩
  · have hs := parent_step u hz
    obtain ⟨away,back⟩ := root_paths (parent u)
    exact ⟨away.tail hs.2.2, .head hs.2.1 back⟩
termination_by depth u
decreasing_by exact (parent_step u hz).1

private theorem example_set : detector nbr (Finset.univ \ {0,28}) := by
  unfold detector
  decide +kernel

private theorem example_size : ((Finset.univ : Finset (Fin 56)) \ {0,28}).card = 54 := by decide

private theorem witness_table : ∀ i j : Fin 56, i < j → (i.val < 28 ↔ j.val < 28) →
    let (a,b) := endpoints i j
    if a=b then (remaining (nbr a) i j).card < 2
    else (remaining (nbr a \ nbr b) i j).card < 2 ∧ (remaining (nbr b \ nbr a) i j).card < 2 := by
  decide +kernel

private theorem monotone_card (A S : Finset (Fin 56)) {i j : Fin 56} (hi : i ∉ S) (hj : j ∉ S) :
    (A ∩ S).card ≤ (remaining A i j).card := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨ha,hs⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_erase.mpr ⟨fun e => hj (e ▸ hs),
    Finset.mem_erase.mpr ⟨fun e => hi (e ▸ hs), ha⟩⟩

private theorem no_pair {S : Finset (Fin 56)} (hs : detector nbr S) {i j : Fin 56}
    (lt : i < j) (part : i.val < 28 ↔ j.val < 28) (hi : i ∉ S) (hj : j ∉ S) : False := by
  obtain ⟨a,b,hab⟩ : ∃ a b, endpoints i j = (a,b) := ⟨_,_,rfl⟩
  have w := witness_table i j lt part
  rw [hab] at w
  by_cases heq : a=b
  · simp only [heq, if_true] at w
    exact (not_lt_of_ge ((hs.1 b).trans (monotone_card (nbr b) S hi hj))) w
  · simp only [heq, if_false] at w
    rcases hs.2 a b heq with h | h
    · exact (not_lt_of_ge (h.trans (monotone_card _ S hi hj))) w.1
    · exact (not_lt_of_ge (h.trans (monotone_card _ S hi hj))) w.2

private theorem minimum_size {S : Finset (Fin 56)} (hs : detector nbr S) : 54 ≤ S.card := by
  have same : ∀ i ∈ Sᶜ, ∀ j ∈ Sᶜ, (i.val < 28 ↔ j.val < 28) → i = j := by
    intro i hi j hj sides
    rw [Finset.mem_compl] at hi hj
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (no_pair hs lt sides hi hj).elim
    · exact eq
    · exact (no_pair hs gt sides.symm hj hi).elim
  have bound (p : Fin 56 → Prop) [DecidablePred p] (side : ∀ i j, p i → p j → (i.val < 28 ↔ j.val < 28)) :
      (Sᶜ.filter p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,pi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,pj⟩ := Finset.mem_filter.mp hj
    exact same i hi j hj (side _ _ pi pj)
  have left := bound (fun i => i.val < 28) (by intros; omega)
  have right := bound (fun i => ¬ i.val < 28) (by intros; omega)
  have split := Finset.card_filter_add_card_filter_not (s := Sᶜ) (fun i => i.val < 28)
  have total := Finset.card_compl S
  simp only [Fintype.card_fin] at total
  omega

theorem result :
  ¬ ∀ (n : ℕ) (N : Fin n → Finset (Fin n)),
    (∀ u, u ∉ N u ∧ (N u).card = 3) →
    (∀ u v, u ∈ N v ↔ v ∈ N u) →
    (∀ u v, Relation.ReflTransGen (fun x y => y ∈ N x) u v) →
    (∃ S, detector N S) → ∃ S, detector N S ∧ 21*S.card ≤ 20*n
:= by
  intro claimed
  obtain ⟨S, good, bound⟩ := claimed 56 nbr cubic symmetric_edges
    (fun u v => (root_paths u).2.trans (root_paths v).1) ⟨_,example_set⟩
  have lower := minimum_size good
  omega

#print axioms result
