module

public import HTTrees.TreeSmallCentralCore
public import HTTrees.ExteriorSmallExactCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n

set_option maxHeartbeats 1500000 in
theorem exterior_tree_small_central_independent {G : SimpleGraph Vₙ} {C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k I : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n) (hI' : I=0 ∨ I=2)
    (hF : ∀ t∈F,t∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (hTree : G.IsTree) {v : Vₙ} (hv : v∈(Finset.univ : Finset Vₙ)) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hC : C⊆outsideClosed G (Finset.univ : Finset Vₙ) v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hM : I=2 → (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X)
    (hm : MinRankOn G (Finset.univ : Finset Vₙ) (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l,
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2)) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ (CovectorField Vₙ) (a' x)
    let N := forestCentralNumerators G ((Finset.univ : Finset Vₙ).erase v) (outsideClosed G (Finset.univ : Finset Vₙ) v) l aL
    let B₀ := ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a
    let D₀ := ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a
    let e := smallNearError k
    let X₀ := transitionX₀ G (Finset.univ : Finset Vₙ) F v a k
    let V := transitionV F v a
    let x1 := ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ X₀ : ℕ) : ℚ)
    ∀ s, QuotaAdmissibleCut (k+1) (k+1) s → 1/3≤s → s≤2/3 →
      (Module.finrank ℚ X₀ : ℚ)≤N.B k s-N.Eq k s →
      x1≤N.C k s-N.P k s →
      (Module.finrank ℚ V : ℚ)≤N.B k (1-s)+N.Et k (1-s) →
      numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
        (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      ∃ beta u, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧
        (F.card : ℚ)≤N.A k beta+N.D k (1-beta)+N.C k s+
          min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+smallRefinedBudget k I ∧
        (u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u) := by
  have hG := hTree.isAcyclic
  let J := outsideClosed G (Finset.univ : Finset Vₙ) v
  let H := (Finset.univ : Finset Vₙ).erase v
  let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ (CovectorField Vₙ) (a' x)
  let N := forestCentralNumerators G H J l aL
  let A₀ := ExteriorAmbient.forestImage G J a
  let B₀ := ExteriorAmbient.forestKernel G J a
  let D₀ := ExteriorAmbient.forestKernel G H a
  have haJ : ∀ x∉J, a x=0 := fun x hx => ha x (fun H => hx (hC H))
  have haL : ∀ x∉C, aL x=0 := by simpa [aL] using ha
  have hanL : ∀ x∈C, aL x≠0 := by simpa [aL] using han
  have hvC : v∉C := fun hc => (mem_outsideClosed.mp (hC hc)).2.1 rfl
  have ha'L : ∀ x∉insert v C, a'L x=0 := by
    intro x hx
    have hne : x≠v := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
    have hxC : x∉C := fun h => hx (Finset.mem_insert.mpr (Or.inr h))
    simp [a'L,a',ha x hxC,hne]
  have han'L : ∀ x∈insert v C, a'L x≠0 := by
    intro x hx
    rcases eq_or_ne x v with rfl|hne
    · simp [a'L,a',ha x hvC]
    · simpa [a'L,a',hne] using han x ((Finset.mem_insert.mp hx).resolve_left hne)
  have hLC : ∀ x∈l,x∉C := by
    intro x hxL hxC
    have H := hC hxC
    rw [← hJ] at H
    exact (Finset.mem_sdiff.mp H).2 (List.mem_toFinset.mpr hxL)
  have hmr := hm.outsideClosed hv
  have hmJ : MinRankOn G J (2*k+3) := by convert hmr using 1; omega
  have bMon : Monotone (N.B k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have dMon : Monotone (N.D k) := by
    intro s t hst
    exact add_le_add (forest_q_mass_mono hG (by convert hmJ using 1; omega) hst)
      (forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega) hst)
  have etMon : Monotone (N.Et k) := homology_correction_mass_mono hG (A:=J) le_rfl
    (by convert hmJ using 1; omega) hCI aL haL (fun x hx => hanL x (Finset.mem_inter.mp hx).2)
  have eqMon : Monotone (N.Eq k) := homology_correction_mass_mono hG (A:=J) le_rfl
    (by convert hmJ using 1; omega) hCI aL haL (fun x hx => hanL x (Finset.mem_inter.mp hx).2)
  have pMon : Monotone (N.P k) := transition_homologyDifference_mass_mono hG hv hC
    (by convert hm using 1; omega) hCI aL a'L haL hanL ha'L han'L
  have HA (s : ℚ) : A₀.atomicCutMass k (k+2) s=N.A k s-N.Et k s := by
    rw [ExteriorAmbient.forestImage_atomic_numerator]
    exact (transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL haL hanL k s).1
  have HB (s : ℚ) (hs : QuotaAdmissibleCut (k+1) (k+1) s) :
      B₀.atomicCutMass (k+1) (k+1) s=N.B k s+N.Et k s := by
    rw [ExteriorAmbient.forestKernel_atomic_numerator]
    have K := (transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL haL hanL k s).2.1
    exact K.trans (congrArg (N.B k s + ·) (N.Et_transport k (Or.inl hs)))
  have HI (s : ℚ) : A₀.atomicCutMass (k+1) (k+1) s=N.B k s-N.Eq k s := by
    rw [ExteriorAmbient.forestImage_atomic_numerator]
    exact (transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL haL hanL k s).2.2.1
  have HD (s : ℚ) (hs : QuotaAdmissibleCut (k+2) k s) :
      D₀.atomicCutMass (k+2) k s=N.D k s+N.Eq k s+N.P k s := by
    rw [ExteriorAmbient.forestKernel_atomic_numerator]
    exact transition_D_atomic_mass l hl hH hJ aL k (Or.inl hs)
  have aMon : Monotone (fun s => N.A k s-N.Et k s) := by
    intro s t hst
    change N.A k s-N.Et k s≤N.A k t-N.Et k t
    rw [← HA,← HA]
    exact A₀.atomicCutMass_mono (by omega) (by convert hA using 1; omega) hst
  have cMon : Monotone (fun s => N.C k s-N.P k s) := by
    intro s t hst
    change N.C k s-N.P k s≤N.C k t-N.P k t
    rw [← forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k s,
      ← forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k t]
    have HH (L : List (Finset Vₙ))
        (HD : ∀ E∈L, (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2)) :
        (L.map (fun E => (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+2) s)).sum ≤
          (L.map (fun E => (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+2) t)).sum := by
      induction L with
      | nil => simp
      | cons E L ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add ((ExteriorAmbient.forestImage G E a).atomicCutMass_mono (by omega)
          (by convert HD E List.mem_cons_self using 1; omega) hst)
          (ih (fun x hx => HD x (List.mem_cons_of_mem _ hx)))
    exact HH _ hdep
  have bEtMon : Monotone (fun s => N.B k s+N.Et k s) := fun _ _ h => add_le_add (bMon h) (etMon h)
  have dEqPMon : Monotone (fun s => N.D k s+N.Eq k s+N.P k s) :=
    fun _ _ h => add_le_add (add_le_add (dMon h) (eqMon h)) (pMon h)
  obtain ⟨⟨z,hz,hy,hwz⟩,⟨u₀,hu₀,hU,hIu⟩,hUR,hWR,hUW⟩ :=
    exterior_transition_atomic_exact_cuts (by omega : 0<k) hF hI v a hn (Or.inl haJ) hA hB hD
  rw [HA] at hy
  rw [HD _ hz.compl] at hwz
  rw [HB _ hu₀] at hU
  rw [HI] at hIu
  have hm' : IsAdmissible G Finset.univ (2*((k+2 : ℕ) : ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2 : ℕ) : ℤ)).toNat
    rw [show (2*((k+2 : ℕ) : ℤ)).toNat=2*k+4 by omega]
    exact hm
  have hNz : ∀ x∈Finset.univ.erase v∩C,a x≠0 := fun x hx => han x (Finset.mem_inter.mp hx).2
  have tB (s : ℚ) (s0 : 0≤s) (s1 : s≤1) : B₀.atomicCutMass (k+1) (k+1) s≤N.B k s+N.Et k s :=
    forestCentralNumerators_B_le hG l hl hH hJ hLC hCI a ha han hmJ s0 s1
  have tD (s : ℚ) (s0 : 0≤s) (s1 : s≤1) : D₀.atomicCutMass (k+2) k s≤N.D k s+N.Eq k s+N.P k s :=
    forestCentralNumerators_D_le hG hv l hl hH hJ hC hCI a a' ha han
      (by simpa [a'L] using ha'L) (by simpa [a'L] using han'L) hm hmb s0 s1
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)≤degreeSpace G J (k+1) :=
    hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a (ha v hvC) (degreeSpace G J (k+1)) hVJ
  dsimp only
  intro s hs hs0 hs1 hx0 hx1 hv' hlarge
  change numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+smallNearError k < _ at hlarge
  rw [forestCentralNumerators_after hv l hl hH hJ hC hCI aL a'L haL hanL ha'L han'L,
    N.after_threshold] at hlarge
  have Hlarge := R.2.2.2.2
  have HM := R.1
  have HIU := R.2.1
  rw [show (fun z => a z+if z=v then 1 else 0) = a' from rfl, Hlarge] at hlarge
  push_cast at hlarge
  have near := tree_small_saturated_refined_cut hTree hk hk' hn' hI' hm' v hM hCI a ha hNz hB hD hUR hWR hUW
  have h4 (hk2 : k=2) (hI2 : I=2) :
      coeff 0 (B₀.normalization (2*k+2))=1 ∧ 4≤coeff 1 (B₀.normalization (2*k+2)) := by
    refine ⟨shiftedNormalized_coeff_zero _ (ExteriorAmbient.forestKernel_hasEmpty G _ a),?_⟩
    exact (tree_link_normalization_for_small_cross hTree hk hk' hn' hm' v (hM hI2) hCI a ha
      (fun x hx => han x (Finset.mem_inter.mp hx).2)).2.2 hk2
  have mI : Monotone (fun s => N.B k s-N.Eq k s) := by
    intro x y h
    change N.B k x-N.Eq k x≤N.B k y-N.Eq k y
    rw [← HI,← HI]
    exact A₀.atomicCutMass_mono (p:=k+1) (q:=k+1) (by omega)
      ((show k+1+(k+1)=2*k+2 by omega).symm ▸ hA) h
  obtain ⟨beta,u,b0,b1,u0,ub,Q,T⟩ :=
    exterior_tree_small_t7_core hk hI' (by omega) B₀ D₀ hB hUR near h4 N
      aMon bEtMon cMon mI etMon eqMon pMon dEqPMon tB tD
      hs0 hs1 hz.bounds.2 hu₀.bounds.1 hy hwz hx0 hx1 hv' hU hIu (by exact_mod_cast HIU) hlarge
  refine ⟨beta,u,b0,b1,u0,ub,?_,T⟩
  rw [HM]
  push_cast
  exact Q

#print axioms exterior_tree_small_central_independent

end HTTrees.Exterior
