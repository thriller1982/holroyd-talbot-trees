module

public import HTTrees.UniformNestedShadow

@[expose] public section

namespace HTTrees

variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]

/-- Lift a coupling of fibre sizes by sampling a uniform coupling
inside each pair of fibres carrying positive mass. -/
theorem liftUniformCoupling_uniformFibers
    (U : Finset α) (V : Finset β) (I : Finset ι) (J : Finset κ)
    (f : α→ι) (g : β→κ) (R : α→β→Prop)
    (hf : ∀ x∈U,f x∈I) (hg : ∀ y∈V,g y∈J)
    (M : ι→κ→ℚ)
    (hn : ∀ i∈I,∀ j∈J,0≤M i j)
    (hMrow : ∀ i∈I, ∑ j∈J,M i j=((U.filter (fun x => f x=i)).card : ℚ)/U.card)
    (hMcol : ∀ j∈J, ∑ i∈I,M i j=((V.filter (fun y => g y=j)).card : ℚ)/V.card)
    (hLoc : ∀ i∈I,∀ j∈J,M i j≠0 →
      ∃ L : α→β→ℚ,
        (∀ x∈U.filter (fun x => f x=i),∀ y∈V.filter (fun y => g y=j),0≤L x y) ∧
        (∀ x∈U.filter (fun x => f x=i), ∑ y∈V.filter (fun y => g y=j),L x y =
          1/((U.filter (fun x => f x=i)).card : ℚ)) ∧
        (∀ y∈V.filter (fun y => g y=j), ∑ x∈U.filter (fun x => f x=i),L x y =
          1/((V.filter (fun y => g y=j)).card : ℚ)) ∧
        ∀ x∈U.filter (fun x => f x=i),∀ y∈V.filter (fun y => g y=j), ¬R x y → L x y=0) :
    ∃ K : α→β→ℚ,
      (∀ x∈U,∀ y∈V,0≤K x y) ∧
      (∀ x∈U,∑ y∈V,K x y=1/(U.card : ℚ)) ∧
      (∀ y∈V,∑ x∈U,K x y=1/(V.card : ℚ)) ∧ ∀ x∈U,∀ y∈V,¬R x y → K x y=0 := by
  classical
  let L (i : ι) (j : κ) : α→β→ℚ :=
    if h : i∈I ∧ j∈J ∧ M i j≠0 then (hLoc i h.1 j h.2.1 h.2.2).choose else fun _ _ => 0
  have LL (i : ι) (j : κ) (hi : i∈I) (hj : j∈J) (hm : M i j≠0) :
      (∀ x∈U.filter (fun x => f x=i),∀ y∈V.filter (fun y => g y=j),0≤ L i j x y) ∧
      (∀ x∈U.filter (fun x => f x=i), ∑ y∈V.filter (fun y => g y=j),L i j x y =
        1/((U.filter (fun x => f x=i)).card : ℚ)) ∧
      (∀ y∈V.filter (fun y => g y=j), ∑ x∈U.filter (fun x => f x=i),L i j x y =
        1/((V.filter (fun y => g y=j)).card : ℚ)) ∧
      ∀ x∈U.filter (fun x => f x=i),∀ y∈V.filter (fun y => g y=j), ¬R x y → L i j x y=0 := by
    have H : i∈I ∧ j∈J ∧ M i j≠0 := ⟨hi,hj,hm⟩
    rw [show L i j=(hLoc i hi j hj hm).choose by simp only [L,dif_pos H]]
    exact (hLoc i hi j hj hm).choose_spec
  let K (x : α) (y : β) := M (f x) (g y)*L (f x) (g y) x y
  refine ⟨K,?_,?_,?_,?_⟩
  · intro x hx y hy
    by_cases h : M (f x) (g y)=0
    · simp [K,h]
    · exact mul_nonneg (hn _ (hf x hx) _ (hg y hy))
        ((LL _ _ (hf x hx) (hg y hy) h).1 _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)
          _ (Finset.mem_filter.mpr ⟨hy,rfl⟩))
  · intro x hx
    let i := f x
    let c : ℚ := (U.filter (fun x' => f x'=i)).card
    have hu : x∈U.filter (fun x' => f x'=i) := Finset.mem_filter.mpr ⟨hx,rfl⟩
    have c0 : 0<c := by
      dsimp only [c]
      exact_mod_cast Finset.card_pos.mpr ⟨x,hu⟩
    have Ksplit := Finset.sum_fiberwise_of_maps_to hg (K x)
    refine Ksplit.symm.trans ?_
    have E (j : κ) (hj : j∈J) :
        (∑ y∈V.filter (fun y => g y=j),K x y)=M i j*(1/c) := by
      have F (y : β) (hy : y∈V.filter (fun y => g y=j)) : K x y=M i j*L i j x y := by
        dsimp only [K,i]
        rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl F,← Finset.mul_sum]
      by_cases h : M i j=0
      · simp [h]
      · rw [(LL i j (hf x hx) hj h).2.1 x hu]
    rw [Finset.sum_congr rfl E,← Finset.sum_mul,hMrow i (hf x hx)]
    change (c/(U.card : ℚ))*(1/c)=_
    field_simp [c0.ne']
  · intro y hy
    let j := g y
    let c : ℚ := (V.filter (fun y' => g y'=j)).card
    have hv : y∈V.filter (fun y' => g y'=j) := Finset.mem_filter.mpr ⟨hy,rfl⟩
    have c0 : 0<c := by dsimp only [c]; exact_mod_cast Finset.card_pos.mpr ⟨y,hv⟩
    have Ksplit := Finset.sum_fiberwise_of_maps_to hf (fun x => K x y)
    refine Ksplit.symm.trans ?_
    have E (i : ι) (hi : i∈I) :
        (∑ x∈U.filter (fun x => f x=i),K x y)=M i j*(1/c) := by
      have F (x : α) (hx : x∈U.filter (fun x => f x=i)) : K x y=M i j*L i j x y := by
        dsimp only [K,j]
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl F,← Finset.mul_sum]
      by_cases h : M i j=0
      · simp [h]
      · rw [(LL i j hi (hg y hy) h).2.2.1 y hv]
    rw [Finset.sum_congr rfl E,← Finset.sum_mul,hMcol j (hg y hy)]
    change (c/(V.card : ℚ))*(1/c)=_
    field_simp [c0.ne']
  · intro x hx y hy hxy
    by_cases hm : M (f x) (g y)=0
    · simp [K,hm]
    · unfold K
      rw [(LL _ _ (hf x hx) (hg y hy) hm).2.2.2 _ (Finset.mem_filter.mpr ⟨hx,rfl⟩) _ (Finset.mem_filter.mpr ⟨hy,rfl⟩) hxy,mul_zero]

#print axioms liftUniformCoupling_uniformFibers

end HTTrees
