module

public import HTTrees.TreeSmallCentralClosing
public import HTTrees.ExteriorTreeSmallCentralCases
public import HTTrees.ExteriorTreeSmallPostorder
public import HTTrees.ExteriorTreeSmallOuter

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1500000 in
theorem independent_support_small_excluded {G : SimpleGraph Vₙ} {C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n)
    (hF : ∀ t∈F,t∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (hTree : G.IsTree) {v : Vₙ} (hv : v∈(Finset.univ : Finset Vₙ)) (a : Vₙ → ℚ) (hn : 2*k+2   ≤   n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hC : C⊆outsideClosed G (Finset.univ : Finset Vₙ) v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true)
    (hm : MinRankOn G (Finset.univ : Finset Vₙ) (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2))
    (hS : ((ExteriorAmbient.forestImage G ((Finset.univ : Finset Vₙ).erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a)).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l,
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2))
    (hSM : (maxStar G (k+2) : ℚ)<F.card) :
    let e := smallNearError k
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    (Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) : ℚ)   ≤  
      momentL G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+1) momentR₀ →
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a)) : ℚ)   ≤  
      numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) aL)) (k+1) (k+1) (2/3)+e →
    numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      False := by
  let : Module.Finite ℚ (E ℚ Vₙ) := Module.Finite.of_basis faceBasis
  have hG := hTree.isAcyclic
  let e := smallNearError k
  have he : 0≤e := by unfold e smallNearError; positivity
  let J := outsideClosed G (Finset.univ : Finset Vₙ) v
  let H := (Finset.univ : Finset Vₙ).erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestCentralNumerators G H J l aL
  let A₀ := ExteriorAmbient.forestImage G J a
  let B₀ := ExteriorAmbient.forestKernel G J a
  let D₀ := ExteriorAmbient.forestKernel G H a
  have haL : ∀ x∉C, aL x=0 := by simpa [aL] using ha
  have hanL : ∀ x∈C, aL x≠0 := by simpa [aL] using han
  have hvC : v∉C := fun hc => (mem_outsideClosed.mp (hC hc)).2.1 rfl
  have ha'L : ∀ x∉insert v C, a'L x=0 := by
    intro x hx
    have H := Finset.mem_insert.not.mp hx
    have hxv : x≠v := fun h => H (Or.inl h)
    simp [a'L,a',hxv,ha x (fun h => H (Or.inr h))]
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
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have hLink : N.link=geom (-1)*independenceSeries G J X := rfl
  have hBranch : N.branches=geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum := rfl
  have bMon : Monotone (N.B k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have cMon : Monotone (N.C k) := forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega)
  have etMon : Monotone (N.Et k) := homology_correction_mass_mono hG (A:=J) le_rfl
    (by convert hmJ using 1; omega) hCI aL haL (fun x hx => hanL x (Finset.mem_inter.mp hx).2)
  have eqMon : Monotone (N.Eq k) := homology_correction_mass_mono hG (A:=J) le_rfl
    (by convert hmJ using 1; omega) hCI aL haL (fun x hx => hanL x (Finset.mem_inter.mp hx).2)
  have pMon : Monotone (N.P k) := transition_homologyDifference_mass_mono hG hv hC
    (by convert hm using 1; omega) hCI aL a'L haL hanL ha'L han'L
  have BI (s : ℚ) : A₀.atomicCutMass (k+1) (k+1) s=N.B k s-N.Eq k s := by
    rw [ExteriorAmbient.forestImage_atomic_numerator]
    exact (transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL haL hanL k s).2.2.1
  have hmB : Monotone (fun s => N.B k s-N.Eq k s) := by
    intro s t hst
    change N.B k s-N.Eq k s   ≤   N.B k t-N.Eq k t
    rw [← BI,← BI]
    exact A₀.atomicCutMass_mono (by omega) (by convert hA using 1; omega) hst
  have hmC : Monotone (fun s => N.C k s-N.P k s) := by
    intro s t hst
    change N.C k s-N.P k s   ≤   N.C k t-N.P k t
    rw [← forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k s,
      ← forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k t]
    have HH (L : List (Finset Vₙ))
        (HD : ∀ E∈L, (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2)) :
        (L.map (fun E => (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+2) s)).sum   ≤  
          (L.map (fun E => (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+2) t)).sum := by
      induction L with
      | nil => simp
      | cons E L ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add ((ExteriorAmbient.forestImage G E a).atomicCutMass_mono (by omega)
          (by convert HD E List.mem_cons_self using 1; omega) hst)
          (ih (fun x hx => HD x (List.mem_cons_of_mem _ hx)))
    exact HH _ hdep
  dsimp only
  intro hSingle hBefore hAfter
  change numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) at hAfter
  let I := if (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X then 2 else 0
  have hI0 : I=0 ∨ I=2 := by dsimp [I]; split <;> simp
  have hM2 (h : I=2) : (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X := by
    by_contra! h'
    simp [I,not_le_of_gt h'] at h
  have hM0 (h : I=0) : vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X≤45/100 := by
    by_contra! h'
    simp [I,h'.le] at h
  obtain ⟨s,hs,hx₀,hx₁,hv'⟩ :=
    forestCentralNumerators_middle_exists (by omega : 0<k) hF hI v a hn l hl hH hJ hC hCI ha han hA hB hdep
  by_cases hsMid : (1/3:ℚ)<s ∧ s<2/3
  · obtain ⟨beta,u,hb₀,hb₁,hu₀,hu₁,hM,hAB⟩ :=
      exterior_tree_small_central_independent hk hk' hn' hI0 hF hI hTree hv a hn l hl hH hJ hC hCI ha han hM2 hm hmb
        hA hB hD hdep s hs hsMid.1.le hsMid.2.le hx₀ hx₁ hv' hAfter
    obtain ⟨m,hm0,hmI⟩ := exterior_atomic_small_interp_index (by omega : 0<k) hG hv l hl hH hJ
      N hLink hBranch hm hmb hsMid ⟨hu₀,hu₁⟩ ⟨hb₀,hb₁⟩ hM hAB
    exact tree_small_central_interpolated_excluded hTree hk hk' hn' hI0 hm hReplay v hM0 m hm0 hSM hmI
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)  ≤  degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a (ha v hvC) (degreeSpace G J (k+1)) hVJ
  let X := transitionX F v a
  let X₀ := transitionX₀ G (Finset.univ : Finset Vₙ) F v a k
  let V := transitionV F v a
  let y := Module.finrank ℚ (transitionY F v a)
  let w := Module.finrank ℚ (transitionW F v a)
  let x₀ := Module.finrank ℚ X₀
  let x₁ := Module.finrank ℚ X-x₀
  let v' := Module.finrank ℚ V
  have RA : Module.finrank ℚ ↥((faceSpan F).map (contraction a'))=
      y+x₁+Module.finrank ℚ ↥(X₀⊔V) := R.2.2.2.2
  have Rcut : Module.finrank ℚ ↥(X⊔V)+x₀ =
      Module.finrank ℚ X+Module.finrank ℚ ↥(X₀⊔V) := finrank_sup_cut hVJ
  have Rle : x₀ ≤ Module.finrank ℚ X := Submodule.finrank_mono (inf_le_left : X₀ ≤ X)
  have HE : Module.finrank ℚ ↥((faceSpan F).map (contraction a')) =
      y+Module.finrank ℚ ↥(X⊔V) := by
    have := Rcut
    rw [RA]
    dsimp only [x₁]
    omega
  rw [forestCentralNumerators_after hv l hl hH hJ hC hCI aL a'L haL hanL ha'L han'L,HE] at hAfter
  push_cast at hAfter
  have hw := forestCentralNumerators_small_tail hk hTree hn' hm hF hI v a hn l hl hH hJ hLC hC hCI ha han hA hD hS hAfter
  have HEnd := forest_outer_endpoint_F G hv l hl hH hJ N hLink hBranch k
  apply tree_small_outer_template_excluded hTree hk hk' hn' hm hReplay v hSM
  rw [← HEnd]
  have HF : F.card=y+w+x₁+x₀+v' := R.1
  by_cases hsmall : s   ≤   1/3
  · have Hsingle := R.2.2.2.1
    rw [← forest_single_threshold G J N hLink k,Hsingle] at hSingle
    push_cast at hSingle
    have E := N.outer_of_lower k hsmall hmB hmC cMon hx₀ hx₁ hw hSingle
    rw [HF]
    push_cast
    exact E.trans (add_le_add le_rfl (by linarith only [he]))
  · have hbig : 2/3   ≤   s := by
      by_contra h
      exact hsMid ⟨lt_of_not_ge hsmall,lt_of_not_ge h⟩
    have Hbefore : Module.finrank ℚ ↥((faceSpan F).map (contraction a))=y+x₁+x₀ := R.2.2.1
    rw [forest_independent_before_threshold hv l hl hH hJ hC hCI aL haL hanL k,Hbefore] at hBefore
    push_cast at hBefore
    have E := N.outer_of_upper k hbig (fun _ _ h => add_le_add (bMon h) (etMon h))
      etMon eqMon pMon hv' hw hBefore
    rw [HF]
    push_cast
    exact E

set_option maxHeartbeats 1500000 in
theorem postorder_support_small_excluded {G : SimpleGraph Vₙ} 
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n)
    (hF : ∀ t∈F,t∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (hTree : G.IsTree) {v : Vₙ} (hv : v∈(Finset.univ : Finset Vₙ)) (a : Vₙ → ℚ) (ha : a v=0) (hn : 2*k+2   ≤   n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true)
    (hm : MinRankOn G (Finset.univ : Finset Vₙ) (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l,
      (ExteriorAmbient.forestKernel G E a).HasDepth (2*k+2))
    (hX₀ : ExactAt (contraction a) (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+1))
      (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+2)))
    (hSM : (maxStar G (k+2) : ℚ)<F.card) :
    let e := smallNearError k
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) i)
      (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G ((Finset.univ : Finset Vₙ).erase v) i)
      (degreeSpace G ((Finset.univ : Finset Vₙ).erase v) (i+1))) →
    (∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l, ∀ i<k,
      ExactAt (contraction aL) (degreeSpace G E i) (degreeSpace G E (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G (Finset.univ : Finset Vₙ) i) (degreeSpace G (Finset.univ : Finset Vₙ) (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction a'L) (degreeSpace G (Finset.univ : Finset Vₙ) i) (degreeSpace G (Finset.univ : Finset Vₙ) (i+1))) →
    (Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) : ℚ)   ≤  
      momentL G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+1) momentR₀ →
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a)) : ℚ)   ≤  
      numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) aL)) (k+1) (k+1) (2/3)+e →
    numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      False := by
  let : Module.Finite ℚ (E ℚ Vₙ) := Module.Finite.of_basis faceBasis
  have hG := hTree.isAcyclic
  let e := smallNearError k
  have he : 0≤e := by unfold e smallNearError; positivity
  let J := outsideClosed G (Finset.univ : Finset Vₙ) v
  let H := (Finset.univ : Finset Vₙ).erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestPostorderNumerators G H J l
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have hLink : N.link=geom (-1)*independenceSeries G J X := rfl
  have hBranch : N.branches=geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum := rfl
  have bMon : Monotone (N.B k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have cMon : Monotone (N.C k) := forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega)
  dsimp only
  intro hexJ hexH hexB hexBefore hexAfter hSingle hBefore hAfter
  change numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) at hAfter
  let I := if (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X then 2 else 0
  have hI0 : I=0 ∨ I=2 := by dsimp [I]; split <;> simp
  have hM2 (h : I=2) : (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X := by
    by_contra! h'
    simp [I,not_le_of_gt h'] at h
  have hM0 (h : I=0) : vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X≤45/100 := by
    by_contra! h'
    simp [I,h'.le] at h
  obtain ⟨s,hs,hx₀,hx₁,hv',hmid⟩ :=
    exterior_tree_small_central_postorder hk hk' hn' hI0 hF hI hTree hv a ha hn l hl hH hJ hM2 hm hmb
      hA hB hD hdep hX₀ hexJ hexH hexB hexAfter hAfter
  by_cases hsMid : (1/3:ℚ)<s ∧ s<2/3
  · obtain ⟨beta,u,hb₀,hb₁,hu₀,hu₁,hM,hAB⟩ := hmid hsMid.1.le hsMid.2.le
    obtain ⟨m,hm0,hmI⟩ := exterior_atomic_small_interp_index (by omega : 0<k) hG hv l hl hH hJ
      N hLink hBranch hm hmb hsMid ⟨hu₀,hu₁⟩ ⟨hb₀,hb₁⟩ hM hAB
    exact tree_small_central_interpolated_excluded hTree hk hk' hn' hI0 hm hReplay v hM0 m hm0 hSM hmI
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)  ≤  degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a ha (degreeSpace G J (k+1)) hVJ
  let X := transitionX F v a
  let X₀ := transitionX₀ G (Finset.univ : Finset Vₙ) F v a k
  let V := transitionV F v a
  let y := Module.finrank ℚ (transitionY F v a)
  let w := Module.finrank ℚ (transitionW F v a)
  let x₀ := Module.finrank ℚ X₀
  let x₁ := Module.finrank ℚ X-x₀
  let v' := Module.finrank ℚ V
  have RA : Module.finrank ℚ ↥((faceSpan F).map (contraction a'))=
      y+x₁+Module.finrank ℚ ↥(X₀⊔V) := R.2.2.2.2
  have Rcut : Module.finrank ℚ ↥(X⊔V)+x₀ =
      Module.finrank ℚ X+Module.finrank ℚ ↥(X₀⊔V) := finrank_sup_cut hVJ
  have Rle : x₀  ≤  Module.finrank ℚ X := Submodule.finrank_mono (inf_le_left : X₀  ≤  X)
  have HE : Module.finrank ℚ ↥((faceSpan F).map (contraction a')) =
      y+Module.finrank ℚ ↥(X⊔V) := by
    have := Rcut
    rw [RA]
    dsimp only [x₁]
    omega
  rw [HE] at hAfter
  push_cast at hAfter
  have hw := forest_postorder_small_tail hv hk hTree hn' hF hI a a'L hn l hl hH hJ hA hD
    (fun i hi => hexJ i (by omega)) hexH hexAfter hAfter
  have HEnd := forest_outer_endpoint_F G hv l hl hH hJ N hLink hBranch k
  have HF : F.card=y+w+x₁+x₀+v' := R.1
  have HX0 : (x₀ : ℚ) ≤ N.B k s := hx₀
  have HX1 : (x₁ : ℚ) ≤ N.C k s := hx₁
  have HV : (v' : ℚ) ≤ N.B k (1-s) := hv'
  have HW : (w : ℚ) ≤ N.D k (1/3)+e := hw
  have HFq : (F.card : ℚ)=(y : ℚ)+w+x₁+x₀+v' := by exact_mod_cast HF
  apply tree_small_outer_template_excluded hTree hk hk' hn' hm hReplay v hSM
  rw [← HEnd,HFq]
  by_cases hsmall : s ≤ 1/3
  · have Hsingle : Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v))=y+v' := R.2.2.2.1
    rw [← forest_single_threshold G J N hLink k,Hsingle] at hSingle
    push_cast at hSingle
    have Hsingle' : (y : ℚ)+v' ≤ N.A k (2/3)+N.B k (2/3) := hSingle
    have Hx := HX0.trans (bMon hsmall)
    have Hx' := HX1.trans (cMon (hsmall.trans (show (1/3:ℚ) ≤ 2/3 by norm_num)))
    linarith only [Hx,Hx',HW,Hsingle',he]
  · have hbig : 2/3 ≤ s := by
      by_contra h
      exact hsMid ⟨lt_of_not_ge hsmall,lt_of_not_ge h⟩
    have Hbefore : Module.finrank ℚ ↥((faceSpan F).map (contraction a))=y+x₁+x₀ := R.2.2.1
    rw [forestPostorderNumerators_after hv l hl hH hJ aL k hexBefore,Hbefore] at hBefore
    push_cast at hBefore
    have HB' : (y : ℚ)+x₁+x₀ ≤ N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+e := hBefore
    have HV' := HV.trans (bMon (show 1-s ≤ 1/3 by linarith))
    linarith only [HB',HV',HW]

#print axioms independent_support_small_excluded
#print axioms postorder_support_small_excluded

end HTTrees.Exterior
