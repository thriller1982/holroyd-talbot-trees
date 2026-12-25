module

public import HTTrees.ExteriorSmallNearUniform
public import HTTrees.TreeRankFourLinkCoefficients
public import HTTrees.ExteriorRankFourFallback
public import HTTrees.SmallRefinedErrorBounds

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}
set_option maxHeartbeats 1500000

noncomputable def smallNearError (k : ℕ) : ℚ := ((2*k+2).choose k : ℚ)+1

theorem tree_delete_normalization_for_small_cross {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hn : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*(k+2))) (v : Fin n)
    {C : Finset (Fin n)} (hC : Independent G C) (a : Fin n→ℚ)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0) :
    let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
    let J := if k=2 then 2 else 3
    1≤coeff 1 (B.normalization (2*k+2)) ∧
      ∀ i, i+1<J → coeff (i+1) (B.normalization (2*k+2))≤coeff (i+1+1) (B.normalization (2*k+2)) := by
  let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  let J := if k=2 then 2 else 3
  let f (x : Fin n) := algebraMap ℚ (CovectorField (Fin n)) (a x)
  have f0 : ∀ x∉C,f x=0 := by intro x h; simp [f,ha x h]
  have fN : ∀ x∈Finset.univ.erase v∩C,f x≠0 := by
    intro x h hx
    exact hN x h ((algebraMap ℚ (CovectorField (Fin n))).injective (by simpa only [map_zero,f] using hx))
  have E := tree_delete_cycle_coeff_order (r:=k+2) hG (by omega)
    (by simpa only [Fintype.card_fin] using hn) hm v hC f f0 fN
  dsimp only at E
  rw [show 2*(k+2)-2=2*k+2 by omega] at E
  change 1≤coeff 1 (B.normalization (2*k+2)) ∧ _
  have K : B.normalization (2*k+2)=dimensionNormalize (2*k+2) (cycleSeries G (Finset.univ.erase v) f) :=
    ExteriorAmbient.forestKernel_normalization G _ a _
  refine ⟨by rw [K]; exact E.1.1,?_⟩
  intro i hi
  rw [K]
  change i+1<J at hi
  by_cases h : k=2
  · have eq : i=0 := by simpa [J,h] using hi
    subst i
    exact E.1.2
  · have bound : i≤1 := by dsimp [J] at hi; rw [if_neg h] at hi; omega
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact E.1.2
    · exact E.2 (by omega)

theorem tree_small_near_cross_cut {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hn : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*(k+2))) (v : Fin n)
    {C : Finset (Fin n)} (hC : Independent G C) (a : Fin n→ℚ)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0)
    (A : ExteriorAmbient n) (hA : A.HasDepth (2*k+2))
    (hA0 : (∅ : Finset ℕ)∈covectorGradedFaces A.extended)
    (hB : (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).HasDepth (2*k+2))
    {X Y : Submodule ℚ (E ℚ (Fin n))}
    (hX : X≤A.rational.piece (k+1))
    (hY : Y≤(ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).rational.piece (k+2))
    (hXY : WedgeZero X Y) :
    let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass (k+1) (k+1) s+smallNearError k ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass (k+2) k (1-s)+smallNearError k := by
  have E := tree_delete_normalization_for_small_cross hG hk hn hm v hC a ha hN
  let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  let J := if k=2 then 2 else 3
  have hJ0 : 0<J := by dsimp [J]; split <;> omega
  have hJ : J≤k+2 := by dsimp [J]; split <;> omega
  exact A.atomic_near_cross_cut_small_error B (by omega) hJ0 hJ hA hB hA0
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) hX hY hXY E.1 E.2

/-- The large-β transition inequality (T6), with the smaller
finite-rank error rather than the central binomial error. -/
theorem exterior_tree_transition_small_large_cut {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {F : Finset (Finset (Fin n))} {k : ℕ} (hk : 2≤k)
    (hF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2)) (hI : Intersecting F)
    (v : Fin n) (a : Fin n→ℚ) (hn : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*(k+2)))
    {C : Finset (Fin n)} (hC : Independent G C)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0)
    (S : ExteriorAmbient n) (hS : S.HasDepth (2*k+2))
    (hS0 : (∅ : Finset ℕ)∈covectorGradedFaces S.extended)
    (hSV : transitionX F v a ⊔ transitionV F v a ≤ S.rational.piece (k+1))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).HasDepth (2*k+2))
    (hlarge : (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a).atomicCutMass k (k+2) (2/3) +
      S.atomicCutMass (k+1) (k+1) (2/3)+smallNearError k <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
    (Module.finrank ℚ (transitionW F v a) : ℚ)≤
      (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).atomicCutMass (k+2) k (1/3)+smallNearError k := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a
  let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  have m1 : k+1+(k+1)=2*k+2 := by omega
  have m2 : k+(k+2)=2*k+2 := by omega
  have m3 : k+2+k=2*k+2 := by omega
  obtain ⟨_,hY,hW,_⟩ := transition_space_memberships hF v a
  obtain ⟨hYW,_,hSVW,_⟩ := transition_wedge_relations hF hI v a
  obtain ⟨z,_,hy,hw⟩ := A.atomic_cross_cut B (by omega : 0<k) (by omega : 0<k+2) (by omega)
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  obtain ⟨u,_,_,hx,hwu⟩ := tree_small_near_cross_cut hG hk hn hm v hC a ha hN S hS hS0 hD hSV hW hSVW
  have he : 0≤smallNearError k := by unfold smallNearError; positivity
  exact transition_large_cut_comparison (A.atomicCutMass k (k+2)) (B.atomicCutMass (k+2) k)
    (S.atomicCutMass (k+1) (k+1))
    (A.atomicCutMass_mono (by omega) (m2.symm ▸ hA)) (B.atomicCutMass_mono (by omega) (m3.symm ▸ hD))
    (S.atomicCutMass_mono (by omega) (m1.symm ▸ hS)) he hy hw hx hwu hlarge

/-- The last row of (T5) with the smaller common error; the exact
intersection cut is retained even when the near-cross cut is smaller. -/
theorem exterior_tree_transition_small_basic_cut {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {F : Finset (Finset (Fin n))} {k : ℕ} (hk : 2≤k)
    (hF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2)) (hI : Intersecting F)
    (v : Fin n) (a : Fin n→ℚ) (hn : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*(k+2)))
    {C : Finset (Fin n)} (hC : Independent G C)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0)
    (hX₀ : (∀ x∉outsideClosed G Finset.univ v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G Finset.univ v) (k+1))
        (degreeSpace G (outsideClosed G Finset.univ v) (k+2)))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).HasDepth (2*k+2)) :
    let A := ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a
    let B := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
    let DD := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
    let X₀ := transitionX₀ G Finset.univ F v a k
    let U := X₀⊔transitionV F v a
    let I := X₀⊓transitionV F v a
    ∃ u v' : ℚ, 0≤u ∧ u≤v' ∧ v'≤1 ∧
      (Module.finrank ℚ U : ℚ)≤B.atomicCutMass (k+1) (k+1) u+smallNearError k ∧
      (Module.finrank ℚ I : ℚ)≤A.atomicCutMass (k+1) (k+1) (1-u) ∧
      (Module.finrank ℚ (transitionW F v a) : ℚ)≤DD.atomicCutMass (k+2) k (1-v')+smallNearError k := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a
  let B := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
  let DD := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  let X₀ := transitionX₀ G Finset.univ F v a k
  let U := X₀⊔transitionV F v a
  let I := X₀⊓transitionV F v a
  obtain ⟨_,_,hW,hV⟩ := transition_space_memberships hF v a
  obtain ⟨_,_,hXW,hUI⟩ := transition_wedge_relations hF hI v a
  have E : k+1+(k+1)=2*k+2 := by omega
  have hX₀A : X₀≤A.rational.piece (k+1) := transitionX₀_le_image hF v a hX₀
  have hX₀B : X₀≤B.rational.piece (k+1) := hX₀A.trans
    (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz) (contraction_sq_eq_zero a))
  have hUB : U≤B.rational.piece (k+1) := sup_le hX₀B hV
  have hIA : I≤A.rational.piece (k+1) := inf_le_left.trans hX₀A
  have hUW : WedgeZero U (transitionW F v a) := wedgeZero_mono hXW
    (sup_le_sup (inf_le_left : X₀≤transitionX F v a) le_rfl) le_rfl
  obtain ⟨u,hu,HU,HI⟩ := B.atomic_cross_cut A (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
    (E.symm ▸ hB) (E.symm ▸ hA) hUB hIA hUI
  obtain ⟨v',h0,h1,HV,HW⟩ := tree_small_near_cross_cut hG hk hn hm v hC a ha hN B hB
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) hD hUB hW hUW
  have e : 0≤smallNearError k := by unfold smallNearError; positivity
  have mA := A.atomicCutMass_mono (p:=k+1) (q:=k+1) (by omega) (E.symm ▸ hA)
  refine ⟨min u v',v',le_min hu.bounds.1 h0,min_le_right _ _,h1,?_,?_,HW⟩
  · rcases le_total u v' with h|h
    · rw [min_eq_left h]; linarith only [HU,e]
    · rw [min_eq_right h]
      exact HV
  · exact HI.trans (mA (sub_le_sub_left (min_le_left _ _) _))

theorem tree_link_normalization_for_small_cross {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn : 4*(k+2)≤n)
    (hm : IsAdmissible G Finset.univ (2*((k+2 : ℕ) : ℤ))) (v : Fin n)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X)
    {C : Finset (Fin n)} (hC : Independent G C) (a : Fin n→ℚ)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈outsideClosed G Finset.univ v∩C,a x≠0) :
    let B := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
    1≤coeff 1 (B.normalization (2*k+2)) ∧
      coeff 1 (B.normalization (2*k+2))≤coeff 2 (B.normalization (2*k+2)) ∧
      (k=2 → 4≤coeff 1 (B.normalization (2*k+2))) := by
  let f (x : Fin n) := algebraMap ℚ (CovectorField (Fin n)) (a x)
  have f0 : ∀ x∉C,f x=0 := by intro x h; simp [f,ha x h]
  have fN : ∀ x∈outsideClosed G Finset.univ v∩C,f x≠0 := by
    intro x h hx
    exact hN x h ((algebraMap ℚ (CovectorField (Fin n))).injective (by simpa only [map_zero,f] using hx))
  dsimp only
  rw [ExteriorAmbient.forestKernel_normalization]
  by_cases h : k=2
  · subst k
    have H := tree_rankFour_link_cycle_coeff_order hG (by simpa only [Fintype.card_fin] using hn)
      hm v hY hC f f0 fN
    exact ⟨le_trans (by norm_num) H.1,H.2,fun _ => H.1⟩
  · have H := tree_large_star_link_cycle_coeff_order (r:=k+2) hG (by omega) (by omega)
      (by simpa only [Fintype.card_fin] using hn) hm v hY hC f f0 fN
    dsimp only at H
    rw [show 2*(k+2)-2=2*k+2 by omega] at H
    exact ⟨H.1,H.2,fun e => False.elim (h e)⟩

theorem tree_small_saturated_refined_cut {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k I : ℕ} (hk : 2≤k) (hk' : k≤19) (hn : 4*(k+2)≤n)
    (hI : I=0 ∨ I=2)
    (hm : IsAdmissible G Finset.univ (2*((k+2 : ℕ) : ℤ))) (v : Fin n)
    (hM : I=2 → (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X)
    {C : Finset (Fin n)} (hC : Independent G C) (a : Fin n→ℚ)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0)
    (hL : (ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).HasDepth (2*k+2))
    {U W : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤(ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a).rational.piece (k+1))
    (hW : W≤(ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).rational.piece (k+2))
    (hUW : WedgeZero U W) :
    let A := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
    let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
    let J := if k=2 then 2 else 3
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      RefinedNearError (continuedBadCount (n:=2*k+2) k I s) (continuedBadCount (n:=2*k+2) (k+1) J (1-s))
        ((Module.finrank ℚ U : ℚ)-A.atomicCutMass (k+1) (k+1) s)
        ((Module.finrank ℚ W : ℚ)-B.atomicCutMass (k+2) k (1-s)) := by
  let A := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
  let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  let J := if k=2 then 2 else 3
  have E : k+(k+1)+1=2*k+2 := by omega
  have Hm : MinRankOn G Finset.univ (2*(k+2)) := by
    change MinRankOn G Finset.univ (2*((k+2 : ℕ) : ℤ)).toNat at hm
    have H : (2*((k+2 : ℕ) : ℤ)).toNat=2*(k+2) := by omega
    exact H ▸ hm
  have eB := tree_delete_normalization_for_small_cross hG hk hn Hm v hC a ha hN
  have hs : ∀ x∈outsideClosed G Finset.univ v∩C,a x≠0 := by
    intro x h
    obtain ⟨hl,hc⟩ := Finset.mem_inter.mp h
    exact hN x (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hl).2.1,(mem_outsideClosed.mp hl).1⟩,hc⟩)
  have eA : (0<I → 1≤coeff 1 (A.normalization (2*k+2))) ∧
      (∀ i, i+1<I → coeff (i+1) (A.normalization (2*k+2))≤coeff (i+1+1) (A.normalization (2*k+2))) := by
    rcases hI with rfl | rfl
    · exact ⟨by omega,by omega⟩
    · have h := tree_link_normalization_for_small_cross hG hk hk' hn hm v (hM rfl) hC a ha hs
      exact ⟨fun _ => h.1,fun i hi => by
        have eq : i=0 := by omega
        subst i
        exact h.2.1⟩
  have IJ : I≤k+1 := by omega
  have JJ : J≤k+2 := by dsimp [J]; split <;> omega
  obtain ⟨s,h0,h1,h⟩ := A.refined_atomic_near_cross_cut B (k:=k) (b:=k+1)
    (E.symm ▸ (show 2*k+2≤n by omega)) IJ JJ (E.symm ▸ hL) (E.symm ▸ hD)
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) (ExteriorAmbient.forestKernel_hasEmpty G _ a)
    hU hW hUW (by rw [E]; exact eA.1) (fun _ => by rw [E]; exact eB.1) (by rw [E]; exact eA.2) (by rw [E]; exact eB.2)
  rw [E] at h
  exact ⟨s,h0,h1,h⟩

#print axioms tree_small_near_cross_cut
#print axioms tree_small_saturated_refined_cut
#print axioms tree_link_normalization_for_small_cross
#print axioms exterior_tree_transition_small_basic_cut
#print axioms exterior_tree_transition_small_large_cut

end HTTrees.Exterior
