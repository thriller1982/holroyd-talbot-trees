module

public import HTTrees.TreeInitialPairLift

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type} [LinearOrder V]

noncomputable def initialPairOneTrace (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  (F.filter fun A => x∈A ∧ y∉A).image fun A => A.erase x

noncomputable def initialPairCentered (F : Finset (Finset V)) (x y q : V) : Finset (Finset V) :=
  ((initialPairOneTrace F x y).filter (q∈ ·)).image fun A => A.erase q

theorem initial_pair_mem_one_trace {F : Finset (Finset V)} {x y : V} {A : Finset V}
    (h : A∈initialPairOneTrace F x y) :
    ∃ B∈F, x∈B ∧ y∉B ∧ A=B.erase x := by
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hB,hx,hy⟩ := Finset.mem_filter.mp hB
  exact ⟨B,hB,hx,hy,rfl⟩

theorem initial_pair_mem_centered {F : Finset (Finset V)} {x y q : V} {A : Finset V}
    (h : A∈initialPairCentered F x y q) :
    ∃ B∈F, x∈B ∧ y∉B ∧ q∈B.erase x ∧ A=(B.erase x).erase q := by
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨C,qC⟩ := Finset.mem_filter.mp hC
  obtain ⟨B,hB,bx,by',rfl⟩ := initial_pair_mem_one_trace C
  exact ⟨B,hB,bx,by',qC,rfl⟩

theorem initial_pair_one_trace_domain {G : SimpleGraph V} {D : Finset V} {p x y : V}
    (hxp : G.Adj x p) {r : ℕ} (hr : 1≤r) {F : Finset (Finset V)} (hF : F⊆degreeFaces G D r) :
    initialPairOneTrace F x y⊆degreeFaces G (((D.erase x).erase y).erase p) (r-1) := by
  intro A h
  obtain ⟨B,b,bx,by',rfl⟩ := initial_pair_mem_one_trace h
  obtain ⟨bd,bi,bc⟩ := mem_degreeFaces.mp (hF b)
  refine mem_degreeFaces.mpr ⟨?_,bi.mono (Finset.erase_subset _ _),?_⟩
  · intro w hw
    obtain ⟨hn,wB⟩ := Finset.mem_erase.mp hw
    simp only [Finset.mem_erase]
    exact ⟨fun e => bi bx (e ▸ wB) hxp.ne hxp,fun e => by' (e ▸ wB),hn,bd wB⟩
  · rw [Finset.card_erase_of_mem bx,bc]

theorem initial_pair_centered_domain {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (hxp : G.Adj x p) {r : ℕ} (hr : 2≤r) {F : Finset (Finset V)} (hF : F⊆degreeFaces G D r) :
    initialPairCentered F x y q⊆degreeFaces G (outsideClosed G ((D.erase x).erase y) q) (r-2) := by
  intro A h
  obtain ⟨B,b,bx,by',bq,rfl⟩ := initial_pair_mem_centered h
  obtain ⟨bd,bi,bc⟩ := mem_degreeFaces.mp (hF b)
  refine mem_degreeFaces.mpr ⟨?_,bi.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),?_⟩
  · intro w hw
    obtain ⟨wq,W⟩ := Finset.mem_erase.mp hw
    obtain ⟨wx,wB⟩ := Finset.mem_erase.mp W
    exact mem_outsideClosed.mpr ⟨Finset.mem_erase.mpr ⟨fun e => by' (e ▸ wB),Finset.mem_erase.mpr ⟨wx,bd wB⟩⟩,
      wq,fun adj => bi (Finset.mem_of_mem_erase bq) wB wq.symm adj⟩
  · rw [Finset.card_erase_of_mem bq,Finset.card_erase_of_mem bx,bc]
    omega

theorem initial_pair_centered_subset_double {F : Finset (Finset V)} {x y q : V}
    (xy : x≠y) (qx : q≠x) (st : LeafStable F q y) :
    initialPairCentered F x y q⊆initialPairDoubleTraces F x y := by
  intro A a
  obtain ⟨B,b,bx,by',bq,rfl⟩ := initial_pair_mem_centered a
  have E := st B b ⟨Finset.mem_of_mem_erase bq,by'⟩
  have xS : x∈leafReplace q y B := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨qx.symm,bx⟩)
  have yS : y∈leafReplace q y B := leafReplace_has_leaf q y B
  apply Finset.mem_image.mpr
  refine ⟨leafReplace q y B,Finset.mem_filter.mpr ⟨E,xS,yS⟩,?_⟩
  ext z
  simp only [leafReplace,Finset.mem_erase,Finset.mem_insert]
  have W : z∈B → z≠y := fun hz e => by' (e ▸ hz)
  tauto

theorem initial_pair_one_trace_cross {F : Finset (Finset V)} {r : ℕ} (hr : 0<r)
    (hu : ∀ A∈F,A.card=r) (hI : Intersecting F) (x y : V) :
    ∀ A∈initialPairOneTrace F x y,∀ B∈initialPairOneTrace F y x,¬Disjoint A B := by
  intro A a B b
  obtain ⟨C,hC,cx,cy,rfl⟩ := initial_pair_mem_one_trace a
  obtain ⟨D,hD,dy,dx,rfl⟩ := initial_pair_mem_one_trace b
  obtain ⟨w,wC,wD⟩ := intersecting_meet hr hu hI hC hD
  exact Finset.not_disjoint_iff.mpr ⟨w,Finset.mem_erase.mpr ⟨fun e => dx (e ▸ wD),wC⟩,
    Finset.mem_erase.mpr ⟨fun e => cy (e ▸ wC),wD⟩⟩

theorem initial_pair_centered_cross {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (hx : G.Adj x p) (hy : G.Adj y q) {r : ℕ} (hr : 0<r)
    {F : Finset (Finset V)} (hF : F⊆degreeFaces G D r) (hI : Intersecting F) :
    ∀ A∈initialPairCentered F x y q,∀ B∈initialPairCentered F y x p,¬Disjoint A B := by
  intro A a B b
  obtain ⟨C,hC,cx,cy,cq,rfl⟩ := initial_pair_mem_centered a
  obtain ⟨T,hT,ty,tx,tp,rfl⟩ := initial_pair_mem_centered b
  have cp : p∉C := fun cp => (mem_degreeFaces.mp (hF hC)).2.1 cx cp hx.ne hx
  have tq : q∉T := fun tq => (mem_degreeFaces.mp (hF hT)).2.1 ty tq hy.ne hy
  obtain ⟨w,wC,wT⟩ := intersecting_meet hr (fun A h => (mem_degreeFaces.mp (hF h)).2.2) hI hC hT
  exact Finset.not_disjoint_iff.mpr ⟨w,
    Finset.mem_erase.mpr ⟨fun e => tq (e ▸ wT),Finset.mem_erase.mpr ⟨fun e => tx (e ▸ wT),wC⟩⟩,
    Finset.mem_erase.mpr ⟨fun e => cp (e ▸ wC),Finset.mem_erase.mpr ⟨fun e => cy (e ▸ wC),wT⟩⟩⟩

#print axioms initial_pair_one_trace_domain
#print axioms initial_pair_centered_domain
#print axioms initial_pair_centered_subset_double
#print axioms initial_pair_one_trace_cross
#print axioms initial_pair_centered_cross

theorem initial_pair_one_plus_both_le_fibre (F : Finset (Finset V)) (x y : V) :
    (initialPairOneTrace F x y).card+(initialPairBoth F x y).card≤(F.filter (x∈ ·)).card := by
  have K := (F.filter (x∈ ·)).card_filter_add_card_filter_not (p:=(y∈ ·))
  have L : (initialPairBoth F x y)=(F.filter (x∈ ·)).filter (y∈ ·) := by
    ext A
    simp only [initialPairBoth,Finset.mem_filter]
    tauto
  have M : (F.filter (fun A => x∈A ∧ y∉A))=(F.filter (x∈ ·)).filter (y∉ ·) := by
    ext A
    simp only [Finset.mem_filter]
    tauto
  have Z : (initialPairOneTrace F x y).card≤(F.filter (fun A => x∈A ∧ y∉A)).card :=
    Finset.card_image_le
  rw [← L,← M] at K
  omega

#print axioms initial_pair_one_plus_both_le_fibre

theorem initial_pair_one_card (F : Finset (Finset V)) (x y : V) :
    (initialPairOneTrace F x y).card=(F.filter fun A => x∈A ∧ y∉A).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB E
  have a : x∈A := (Finset.mem_filter.mp hA).2.1
  have b : x∈B := (Finset.mem_filter.mp hB).2.1
  have Q := congrArg (insert x) E
  simpa only [Finset.insert_erase a,Finset.insert_erase b] using Q

theorem initial_pair_four_card (F : Finset (Finset V)) (x y : V) :
    (initialPairNone F x y).card+(initialPairBoth F x y).card+
      ((initialPairOneTrace F x y).card+(initialPairOneTrace F y x).card)=F.card := by
  have H := F.card_filter_add_card_filter_not (p:=(x∈ ·))
  have A := (F.filter (x∈ ·)).card_filter_add_card_filter_not (p:=(y∈ ·))
  have B := (F.filter (x∉ ·)).card_filter_add_card_filter_not (p:=(y∈ ·))
  have a : (F.filter (x∈ ·)).filter (y∈ ·)=initialPairBoth F x y := by
    ext S
    simp only [initialPairBoth,Finset.mem_filter]
    tauto
  have b : (F.filter (x∈ ·)).filter (y∉ ·)=F.filter fun S => x∈S ∧ y∉S := by
    ext S
    simp only [Finset.mem_filter]
    tauto
  have c : (F.filter (x∉ ·)).filter (y∈ ·)=F.filter fun S => y∈S ∧ x∉S := by
    ext S
    simp only [Finset.mem_filter]
    tauto
  have d : (F.filter (x∉ ·)).filter (y∉ ·)=initialPairNone F x y := by
    ext S
    simp only [initialPairNone,Finset.mem_filter]
    tauto
  rw [a,b] at A
  rw [c,d] at B
  rw [initial_pair_one_card,initial_pair_one_card]
  omega

#print axioms initial_pair_four_card

theorem initial_pair_rank_le_lift_and_centered {G : SimpleGraph V} {D : Finset V}
    {x y p q : V} (xy : x≠y) (hx : G.Adj x p) (hy : G.Adj y q)
    {r : ℕ} {F : Finset (Finset V)} (hF : F⊆degreeFaces G D r)
    {a : V → ℚ} (ha : ∀ v, v≠x → v≠y → a v=0) :
    familyContractionRank F a≤(initialPairLifted F x y p q).card+
      ((initialPairCentered F x y q).card+(initialPairCentered F y x p).card) := by
  let C := (initialPairCentered F x y q).image (insert q)
  let D' := (initialPairCentered F y x p).image (insert p)
  let U := initialPairFree F x y p q
  have P {A : Finset V} (h : A∈initialPairOneTrace F x y) : p∉A := by
    obtain ⟨B,hB,bx,_,rfl⟩ := initial_pair_mem_one_trace h
    intro hp
    exact (mem_degreeFaces.mp (hF hB)).2.1 bx (Finset.mem_of_mem_erase hp) hx.ne hx
  have Q {A : Finset V} (h : A∈initialPairOneTrace F y x) : q∉A := by
    obtain ⟨B,hB,by',_,rfl⟩ := initial_pair_mem_one_trace h
    intro hq
    exact (mem_degreeFaces.mp (hF hB)).2.1 by' (Finset.mem_of_mem_erase hq) hy.ne hy
  have S : initialPairSingleTraces F x y⊆U∪(C∪D') := by
    intro A a
    rcases Finset.mem_union.mp a with a1|a2
    · by_cases aq : q∈A
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨A.erase q,Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨a1,aq⟩,rfl⟩,Finset.insert_erase aq⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,P a1,aq⟩)
    · by_cases ap : p∈A
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨A.erase p,Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨a2,ap⟩,rfl⟩,Finset.insert_erase ap⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,ap,Q a2⟩)
  have B := (Finset.card_le_card S).trans
    ((Finset.card_union_le U (C∪D')).trans
      (add_le_add_right ((Finset.card_union_le C D').trans (add_le_add Finset.card_image_le Finset.card_image_le)) _))
  have N := initial_pair_trace_rank_le F xy a ha
  have K := initial_pair_lifted_card F x y p q
  change _=U.card+_ at K
  omega

#print axioms initial_pair_rank_le_lift_and_centered

end HTTrees.Exterior
