module

public import HTTrees.ExteriorTransitionFirstLarge

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type} [LinearOrder V]

noncomputable def initialPairBoth (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  F.filter fun A => x∈A ∧ y∈A

noncomputable def initialPairSingleTraces (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  ((F.filter fun A => x∈A ∧ y∉A).image fun A => A.erase x) ∪
  ((F.filter fun A => y∈A ∧ x∉A).image fun A => A.erase y)

theorem initial_pair_trace_rank_le (F : Finset (Finset V)) {x y : V} (hne : x≠y)
    (a : V → ℚ) (ha : ∀ z, z≠x → z≠y → a z=0) :
    familyContractionRank F a≤(initialPairSingleTraces F x y).card+(initialPairBoth F x y).card := by
  let S := faceSpan (K:=ℚ) (initialPairSingleTraces F x y)
  let T := faceSpan (K:=ℚ) (initialPairBoth F x y)
  let B := T.map (contraction a)
  letI : Module.Finite ℚ S := Module.Finite.of_basis (faceSpanBasis (initialPairSingleTraces F x y))
  letI : Module.Finite ℚ T := Module.Finite.of_basis (faceSpanBasis (initialPairBoth F x y))
  letI : Module.Finite ℚ B := by dsimp only [B]; infer_instance
  have H (A : Finset V) (w z : V) (hw : w∈A) (hz : z∉A)
      (hz0 : ∀ q, q≠w → q≠z → a q=0) :
      contraction a (faceBasis A)=(((-1:ℚ)^position A w)*a w) • faceBasis (A.erase w) := by
    rw [contraction_basis]
    apply Finset.sum_eq_single_of_mem w hw
    intro q hq hne
    rw [hz0 q hne (fun he => hz (he ▸ hq)),mul_zero,zero_smul]
  have sub : (faceSpan (K:=ℚ) F).map (contraction a)≤S⊔B := by
    rw [faceSpan,Submodule.map_span,← Set.image_comp]
    apply Submodule.span_le.mpr
    rintro u ⟨A,hA,rfl⟩
    change contraction a (faceBasis A)∈S⊔B
    by_cases hx : x∈A <;> by_cases hy : y∈A
    · apply (le_sup_right : B≤S⊔B)
      exact Submodule.mem_map.mpr ⟨faceBasis A,basis_mem_faceSpan (Finset.mem_filter.mpr ⟨hA,hx,hy⟩),rfl⟩
    · rw [H A x y hx hy ha]
      apply (le_sup_left : S≤S⊔B)
      apply Submodule.smul_mem
      exact basis_mem_faceSpan (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨A,Finset.mem_filter.mpr ⟨hA,hx,hy⟩,rfl⟩))
    · rw [H A y x hy hx (fun z hz hzx => ha z hzx hz)]
      apply (le_sup_left : S≤S⊔B)
      apply Submodule.smul_mem
      exact basis_mem_faceSpan (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨A,Finset.mem_filter.mpr ⟨hA,hy,hx⟩,rfl⟩))
    · have hzero : contraction a (faceBasis A)=0 := by
        rw [contraction_basis]
        exact Finset.sum_eq_zero fun z hz => by
          rw [ha z (fun he => hx (he ▸ hz)) (fun he => hy (he ▸ hz)),mul_zero,zero_smul]
      rw [hzero]
      exact Submodule.zero_mem _
  have Bdim : Module.finrank ℚ B≤(initialPairBoth F x y).card := by
    change Module.finrank ℚ (T.map (contraction a))≤_
    have B₀ := Submodule.finrank_map_le (contraction a) T
    rw [show Module.finrank ℚ T=(initialPairBoth F x y).card by
      exact (Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) (initialPairBoth F x y))).trans (Fintype.card_coe _)] at B₀
    exact B₀
  have Sdim : Module.finrank ℚ S=(initialPairSingleTraces F x y).card :=
    (Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) (initialPairSingleTraces F x y))).trans (Fintype.card_coe _)
  change Module.finrank ℚ ((faceSpan F).map (contraction a))≤_
  exact (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_add_le_finrank_add_finrank S B).trans (add_le_add Sdim.le Bdim))

#print axioms initial_pair_trace_rank_le

end HTTrees.Exterior
