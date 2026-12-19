module

public import HTTrees.LexLocalShadow

@[expose] public section

namespace HTTrees

variable {n : ℕ}

theorem rankPrefix_is_lex_first {A S T : Finset (Fin n)} {j : ℕ}
    (hS : IsRankPrefix S A j) (hT : T⊆A) (hk : T.card=j) :
    S=T ∨ lexEarlier S T := by
  classical
  by_cases h : S⊆T
  · exact Or.inl (Finset.eq_of_subset_of_card_le h (by rw [hS.2.1,hk]))
  · right
    change ¬ (∀ a, a∈S → a∈T) at h
    push_neg at h
    obtain ⟨x,hx,hxn⟩ := h
    refine ⟨x,hx,hxn,?_⟩
    intro y hy hyn
    apply lt_of_not_ge
    intro hyx
    rcases lt_or_eq_of_le hyx with hlt | rfl
    · exact hyn (hS.2.2 x hx y (hT hy) hlt)
    · exact hxn hy

theorem lexEarlier_trichotomy {A B : Finset (Fin n)} :
    lexEarlier A B ∨ A=B ∨ lexEarlier B A := by
  rcases lt_trichotomy (toColex (reverseCompl A))
    (toColex (reverseCompl B)) with h | h | h
  · exact Or.inl (lexEarlier_iff_reverseCompl_colex.mpr h)
  · exact Or.inr (Or.inl ((reverseCompl_injective n) (toColex.injective h)))
  · exact Or.inr (Or.inr (lexEarlier_iff_reverseCompl_colex.mpr h))

theorem lexInitial_subset_of_card_le {P Q : Finset (Finset (Fin n))} {k : ℕ}
    (hP : LexInitial P k) (hQ : LexInitial Q k) (hc : P.card≤Q.card) : P⊆Q := by
  intro A hA
  by_contra hn
  have H : Q⊆P := by
    intro B hB
    rcases lexEarlier_trichotomy (A:=A) (B:=B) with h | rfl | h
    · exact False.elim (hn (hQ.2 B hB A (hP.1 hA) h))
    · exact False.elim (hn hB)
    · exact hP.2 A hA B (hQ.1 hB) h
  exact hn ((Finset.eq_of_subset_of_card_le H hc).symm ▸ hA)

/-- If every k-set has at least j entries in the lower block, all
completions of a lower-block lex segment form a full lex segment. -/
theorem lexInitial_boundedUpperLayer {R : Finset (Fin n)} {Z : Finset (Finset (Fin n))}
    {j k : ℕ} (hj : j≤k)
    (hR : ∀ x∈R,∀ y,y<x → y∈R)
    (hAR : ∀ A : Finset (Fin n), A.card=k → j≤(A∩R).card)
    (hZ : LexInitialIn R Z j) : LexInitial (boundedUpperLayer Finset.univ k Z) k := by
  refine ⟨fun _ h => (mem_boundedUpperLayer.mp h).2.1,?_⟩
  intro A hA B hBk hBA
  obtain ⟨_,hAk,C,hC,hCA⟩ := mem_boundedUpperLayer.mp hA
  obtain ⟨AP,hAP⟩ := exists_rankPrefix A (hAk.symm ▸ hj)
  obtain ⟨BP,hBP⟩ := exists_rankPrefix B (hBk.symm ▸ hj)
  have hapR := rankPrefix_subset_initial hAP hR (hAR A hAk)
  have hbpR := rankPrefix_subset_initial hBP hR (hAR B hBk)
  have HAP : AP∈Z := by
    rcases rankPrefix_is_lex_first hAP hCA (hZ.1 C hC).2 with rfl | h
    · exact hC
    · exact hZ.2 C hC AP hapR hAP.2.1 h
  have HBP : BP∈Z := by
    rcases rankPrefix_lexEarlier_or_eq hAP hBP hBA with rfl | h
    · exact HAP
    · exact hZ.2 AP HAP BP hbpR hBP.2.1 h
  exact mem_boundedUpperLayer.mpr ⟨Finset.subset_univ _,hBk,BP,HBP,hBP.1⟩

def terminalBase (R : Finset (Fin n)) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (U.filter fun A => Rᶜ⊆A).image (fun A => A∩R)

theorem terminalBase_card (R : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    (terminalBase R U).card = (U.filter fun A => Rᶜ⊆A).card := by
  unfold terminalBase
  apply Finset.card_image_of_injOn
  intro A hA B hB H
  have H₀ (C : Finset (Fin n)) (hC : Rᶜ⊆C) : C∩R ∪ Rᶜ=C := by
    ext x
    by_cases h : x∈R
    · simp [h]
    · have h' := hC (Finset.mem_compl.mpr h)
      simp [h,h']
  change A∩R=B∩R at H
  rw [← H₀ A (Finset.mem_filter.mp hA).2,← H₀ B (Finset.mem_filter.mp hB).2,H]

/-- Initial lex replacement weakly increases the number of sets containing
the final block, whenever the original family is closed under completions
of a seed. Shifted families have this closure. -/
theorem lexInitial_terminal_count_ge {R : Finset (Fin n)} {U Q : Finset (Finset (Fin n))} {k : ℕ}
    (hR : ∀ x∈R,∀ y,y<x → y∈R) (he : Rᶜ.card≤k) (hk : k≤n)
    (hU : (U : Set (Finset (Fin n))).Sized k)
    (hQ : LexInitial Q k) (hc : U.card≤Q.card)
    (hclosed : boundedUpperLayer Finset.univ k (terminalBase R U) ⊆ U) :
    (U.filter fun A => Rᶜ⊆A).card ≤ (Q.filter fun A => Rᶜ⊆A).card := by
  classical
  let j := k-Rᶜ.card
  let Y := terminalBase R U
  have hj : j≤k := Nat.sub_le ..
  have hAR (A : Finset (Fin n)) (hAk : A.card=k) : j≤(A∩R).card := by
    have H := Finset.card_sdiff_add_card_inter (s:=A) (t:=R)
    have Hsub : A\R⊆Rᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    have Hle := Finset.card_le_card Hsub
    dsimp [j]
    omega
  have hY (D : Finset (Fin n)) (hD : D∈Y) : D⊆R ∧ D.card=j := by
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hAu,hAcomp⟩ := Finset.mem_filter.mp hA
    have heq : A\R=Rᶜ := Finset.Subset.antisymm
      (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
      (fun x hx => Finset.mem_sdiff.mpr ⟨hAcomp hx,Finset.mem_compl.mp hx⟩)
    have H := Finset.card_sdiff_add_card_inter (s:=A) (t:=R)
    rw [heq,hU hAu] at H
    exact ⟨Finset.inter_subset_right,by dsimp [j]; omega⟩
  have hjR : j≤R.card := by
    rw [Finset.card_compl,Fintype.card_fin] at he
    have HR : R.card≤n := by simpa using Finset.card_le_univ R
    dsimp [j]
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨Z,hcard,hZ,hmin⟩ := exists_local_lex_shadow_minimizer hjR hY
  have hsub : boundedUpperLayer Finset.univ k Z⊆Q := by
    apply lexInitial_subset_of_card_le (lexInitial_boundedUpperLayer hj hR hAR hZ) hQ
    have H : (boundedUpperLayer (Finset.univ : Finset (Fin n)) k Z).card ≤
        (boundedUpperLayer Finset.univ k Y).card := by
      apply boundedUpperLayer_card_le_of_split Finset.univ R k
      · intro A hA; simpa using (hZ.1 A hA).1
      · intro A hA; simpa using (hY A hA).1
      · intro q _; simpa using hmin q
    exact H.trans ((Finset.card_le_card hclosed).trans hc)
  have HZ : Z⊆terminalBase R Q := by
    intro A hA
    have hdis : Disjoint A Rᶜ := Finset.disjoint_left.mpr (fun x hx hxc =>
      (Finset.mem_compl.mp hxc) ((hZ.1 A hA).1 hx))
    refine Finset.mem_image.mpr ⟨A∪Rᶜ,Finset.mem_filter.mpr ⟨hsub (mem_boundedUpperLayer.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdis,(hZ.1 A hA).2,
         show j+Rᶜ.card=k by dsimp [j]; omega], A,hA,Finset.subset_union_left⟩),Finset.subset_union_right⟩,?_⟩
    ext x
    by_cases h : x∈R
    · simp [h]
    · have hna : x∉A := fun hx => h ((hZ.1 A hA).1 hx)
      simp [h,hna]
  have HH := Finset.card_le_card HZ
  rwa [hcard,terminalBase_card,terminalBase_card] at HH

#print axioms lexInitial_terminal_count_ge

end HTTrees
