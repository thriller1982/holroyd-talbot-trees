module

public import HTTrees.TreeInitialPairTraceRank
public import HTTrees.TreeInitialPairDomains
public import HTTrees.TreeLeafCompression

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type} [LinearOrder V]

noncomputable def initialPairNone (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  F.filter fun A => x∉A ∧ y∉A

noncomputable def initialPairDoubleTraces (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  (initialPairBoth F x y).image fun A => (A.erase x).erase y

noncomputable def initialPairFree (F : Finset (Finset V)) (x y p q : V) : Finset (Finset V) :=
  (initialPairSingleTraces F x y).filter fun A => p∉A ∧ q∉A

noncomputable def initialPairLifted (F : Finset (Finset V)) (x y p q : V) : Finset (Finset V) :=
  initialPairFree F x y p q ∪ (initialPairDoubleTraces F x y).image (insert x)

theorem initial_pair_mem_free {F : Finset (Finset V)} {x y p q : V} {A : Finset V}
    (h : A∈initialPairFree F x y p q) :
    (∃ B∈F, x∈B ∧ y∉B ∧ A=B.erase x) ∨ (∃ B∈F, y∈B ∧ x∉B ∧ A=B.erase y) := by
  obtain ⟨S,_⟩ := Finset.mem_filter.mp h
  rcases Finset.mem_union.mp S with H|H
  · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp H
    exact Or.inl ⟨B,(Finset.mem_filter.mp hB).1,(Finset.mem_filter.mp hB).2.1,(Finset.mem_filter.mp hB).2.2,rfl⟩
  · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp H
    exact Or.inr ⟨B,(Finset.mem_filter.mp hB).1,(Finset.mem_filter.mp hB).2.1,(Finset.mem_filter.mp hB).2.2,rfl⟩

theorem initial_pair_double_card (F : Finset (Finset V)) (x y : V) :
    (initialPairDoubleTraces F x y).card=(initialPairBoth F x y).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB E
  have a : x∈A ∧ y∈A := (Finset.mem_filter.mp hA).2
  have b : x∈B ∧ y∈B := (Finset.mem_filter.mp hB).2
  change (A.erase x).erase y=(B.erase x).erase y at E
  ext w
  have Q : w∈(A.erase x).erase y ↔ w∈(B.erase x).erase y := by rw [E]
  simp only [Finset.mem_erase] at Q
  by_cases wx : w=x
  · subst w
    exact iff_of_true a.1 b.1
  by_cases wy : w=y
  · subst w
    exact iff_of_true a.2 b.2
  simpa [wx,wy] using Q

theorem initial_pair_lifted_card (F : Finset (Finset V)) (x y p q : V) :
    (initialPairLifted F x y p q).card=
      (initialPairFree F x y p q).card+(initialPairBoth F x y).card := by
  have xfree (A : Finset V) (h : A∈initialPairFree F x y p q) : x∉A := by
    rcases initial_pair_mem_free h with ⟨B,_,_,_,rfl⟩|⟨B,_,_,hx,rfl⟩
    · simp
    · exact fun hz => hx (Finset.mem_of_mem_erase hz)
  have xdouble (A : Finset V) (h : A∈initialPairDoubleTraces F x y) : x∉A := by
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp h
    simp
  have inj : Set.InjOn (insert x) (↑(initialPairDoubleTraces F x y):Set (Finset V)) := by
    intro A a B b E
    have H := congrArg (fun S : Finset V => S.erase x) E
    simpa only [Finset.erase_insert (xdouble _ a),Finset.erase_insert (xdouble _ b)] using H
  have dis : Disjoint (initialPairFree F x y p q) ((initialPairDoubleTraces F x y).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro A hA hB
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hB
    exact xfree _ hA (Finset.mem_insert_self _ _)
  rw [initialPairLifted,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,initial_pair_double_card]

theorem initial_pair_lifted_domains {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (xy : x≠y) (hx : ∀ w∈D, G.Adj x w → w=p) (hxp : G.Adj x p) (hyq : G.Adj y q)
    {r : ℕ} (hr : 2≤r) {F : Finset (Finset V)} (hF : F⊆degreeFaces G D r) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    initialPairNone F x y⊆degreeFaces G E r ∧
    initialPairDoubleTraces F x y⊆degreeFaces G U (r-2) ∧
    initialPairLifted F x y p q⊆degreeFaces G (insert x U) (r-1) := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  have pno (B : Finset V) (hb : B∈F) (h : x∈B) : p∉B := fun hp =>
    (mem_degreeFaces.mp (hF hb)).2.1 h hp hxp.ne hxp
  have qno (B : Finset V) (hb : B∈F) (h : y∈B) : q∉B := fun hq =>
    (mem_degreeFaces.mp (hF hb)).2.1 h hq hyq.ne hyq
  have dd : initialPairDoubleTraces F x y⊆degreeFaces G U (r-2) := by
    intro A a
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨hb,bx,by'⟩ := Finset.mem_filter.mp hb
    obtain ⟨bs,bi,bc⟩ := mem_degreeFaces.mp (hF hb)
    have byE : y∈B.erase x := Finset.mem_erase.mpr ⟨xy.symm,by'⟩
    refine mem_degreeFaces.mpr ⟨?_,bi.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),?_⟩
    · intro w hw
      obtain ⟨hnY,hwE⟩ := Finset.mem_erase.mp hw
      obtain ⟨hnX,hwB⟩ := Finset.mem_erase.mp hwE
      simp only [U,E,Finset.mem_erase]
      exact ⟨fun e => qno B hb by' (e ▸ hwB),fun e => pno B hb bx (e ▸ hwB),hnY,hnX,bs hwB⟩
    · rw [Finset.card_erase_of_mem byE,Finset.card_erase_of_mem bx,bc]
      omega
  have single {A B : Finset V} {u w : V} (hb : B∈F) (bu : u∈B)
      (Aeq : A=B.erase u) (_bw : w∉B) (ap : p∉A) (aq : q∉A) (ax : x∉A) (ay : y∉A) :
      A∈degreeFaces G (insert x U) (r-1) := by
    obtain ⟨bs,bi,bc⟩ := mem_degreeFaces.mp (hF hb)
    have asub : A⊆B := by rw [Aeq]; exact Finset.erase_subset _ _
    refine mem_degreeFaces.mpr ⟨?_,bi.mono asub,?_⟩
    · intro z hz
      apply Finset.mem_insert_of_mem
      simp only [U,E,Finset.mem_erase]
      exact ⟨fun he => aq (he ▸ hz),fun he => ap (he ▸ hz),fun he => ay (he ▸ hz),fun he => ax (he ▸ hz),bs (asub hz)⟩
    · rw [Aeq,Finset.card_erase_of_mem bu,bc]
  change initialPairNone F x y⊆degreeFaces G E r ∧
    initialPairDoubleTraces F x y⊆degreeFaces G U (r-2) ∧
    initialPairLifted F x y p q⊆degreeFaces G (insert x U) (r-1)
  refine ⟨?_,dd,?_⟩
  · intro A a
    obtain ⟨af,ax,ay⟩ := Finset.mem_filter.mp a
    obtain ⟨asub,ai,ac⟩ := mem_degreeFaces.mp (hF af)
    refine mem_degreeFaces.mpr ⟨?_,ai,ac⟩
    intro w hw
    simp only [E,Finset.mem_erase]
    exact ⟨fun he => ay (he ▸ hw),fun he => ax (he ▸ hw),asub hw⟩
  · intro A a
    rcases Finset.mem_union.mp a with a|a
    · have hnot := (Finset.mem_filter.mp a).2
      rcases initial_pair_mem_free a with ⟨B,hb,bx,by',rfl⟩|⟨B,hb,by',bx,rfl⟩
      · exact single hb bx rfl by' hnot.1 hnot.2 (by simp) (fun h => by' (Finset.mem_of_mem_erase h))
      · exact single hb by' rfl bx hnot.1 hnot.2 (fun h => bx (Finset.mem_of_mem_erase h)) (by simp)
    · obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨bs,bi,bc⟩ := mem_degreeFaces.mp (dd hb)
      have ni : x∉B := fun z => by have z' := bs z; simp [U,E] at z'
      refine mem_degreeFaces.mpr ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,
        fun z hz => Finset.mem_insert_of_mem (bs hz)⟩,
        independent_insert_iff.mpr ⟨bi,?_⟩,?_⟩
      · intro w hw adj
        have hU : w∈U := bs hw
        simp only [U,E,Finset.mem_erase] at hU
        exact hU.2.1 (hx w hU.2.2.2.2 adj)
      · rw [Finset.card_insert_of_notMem ni,bc]
        omega

#print axioms initial_pair_lifted_card
#print axioms initial_pair_lifted_domains

theorem initial_pair_lifted_cross {F : Finset (Finset V)} {r : ℕ}
    (hr : 0<r) (hu : ∀ A∈F,A.card=r) (hI : Intersecting F) (x y p q : V) :
    (∀ A∈initialPairLifted F x y p q,∀ B∈initialPairNone F x y,¬Disjoint A B) ∧
    (∀ A∈initialPairDoubleTraces F x y,∀ B∈initialPairNone F x y,¬Disjoint A B) := by
  have dbl : ∀ A∈initialPairDoubleTraces F x y,∀ B∈initialPairNone F x y,¬Disjoint A B := by
    intro A a B b
    obtain ⟨C,c,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨bf,bx,by'⟩ := Finset.mem_filter.mp b
    obtain ⟨w,wC,wB⟩ := intersecting_meet hr hu hI (Finset.mem_filter.mp c).1 bf
    exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_erase.mpr ⟨fun e => by' (e ▸ wB),
      Finset.mem_erase.mpr ⟨fun e => bx (e ▸ wB),wC⟩⟩,wB⟩
  refine ⟨?_,dbl⟩
  intro A a B b
  rcases Finset.mem_union.mp a with a|a
  · obtain ⟨bf,bx,by'⟩ := Finset.mem_filter.mp b
    rcases initial_pair_mem_free a with ⟨C,c,_,_,rfl⟩|⟨C,c,_,_,rfl⟩
    · obtain ⟨w,wC,wB⟩ := intersecting_meet hr hu hI c bf
      exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_erase.mpr ⟨fun e => bx (e ▸ wB),wC⟩,wB⟩
    · obtain ⟨w,wC,wB⟩ := intersecting_meet hr hu hI c bf
      exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_erase.mpr ⟨fun e => by' (e ▸ wB),wC⟩,wB⟩
  · obtain ⟨C,c,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨w,wC,wB⟩ := Finset.not_disjoint_iff.mp (dbl C c B b)
    exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_insert_of_mem wC,wB⟩

#print axioms initial_pair_lifted_cross

end HTTrees.Exterior
