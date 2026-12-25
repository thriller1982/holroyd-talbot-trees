module

public import HTTrees.ExteriorAtomicOuter

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1500000 in
theorem independent_support_transition_reduction {G : SimpleGraph Vₙ} {D C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (hG : G.IsAcyclic) {v : Vₙ} (hv : v∈D) (a : Vₙ → ℚ) (hn : 2*k+2   ≤   n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hm : MinRankOn G D (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G (D.erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    (hS : ((ExteriorAmbient.forestImage G (D.erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G D v) a)).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2))
    {e S : ℚ} (he : 0   ≤   e)
    (hBe : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).cutError (k+1) (k+1)   ≤   e)
    (hDe : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+2) k   ≤   e)
    (hSe : ((ExteriorAmbient.forestImage G (D.erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G D v) a)).cutError (k+1) (k+1)   ≤   e)
    (hSstar : coeff (k+1) (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧))   ≤   S)
    (hSM : S<(F.card : ℚ)) :
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    (Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) : ℚ)   ≤  
      momentL G (outsideClosed G D v) (k+1) momentR₀ →
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a)) : ℚ)   ≤  
      numeratorAtomicMass (ratSeries (imageSeries G D aL)) (k+1) (k+1) (2/3)+e →
    numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      ((F.card : ℚ)   ≤   momentL G D (k+2) momentF+2*e) ∨
      ∃ d : ℕ, 1   ≤   d ∧ d   ≤   k ∧ S-2*e/((k : ℚ)/n) <
        momentL G D (k+2) ((1-momentX^d)*momentF)+momentL G (outsideClosed G D v) (k+1) (momentX^d) := by
  let : Module.Finite ℚ (E ℚ Vₙ) := Module.Finite.of_basis faceBasis
  let J := outsideClosed G D v
  let H := D.erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestCentralNumerators G H J l aL
  let A₀ := ExteriorAmbient.forestImage G J a
  let B₀ := ExteriorAmbient.forestKernel G J a
  let D₀ := ExteriorAmbient.forestKernel G H a
  let e₀ := max (B₀.cutError (k+1) (k+1)) (D₀.cutError (k+2) k)
  have he₀ : e₀   ≤   e := max_le hBe hDe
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
  change numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) at hAfter
  have hAfter₀ : numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e₀ <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) := by
    linarith only [hAfter,he₀]
  obtain ⟨s,hs,hx₀,hx₁,hv'⟩ :=
    forestCentralNumerators_middle_exists hk hF hI v a hn l hl hH hJ hC hCI ha han hA hB hdep
  by_cases hsMid : (1/3:ℚ)<s ∧ s<2/3
  · obtain ⟨beta,u,hb₀,hb₁,hu₀,hu₁,hM,hAB⟩ :=
      exterior_atomic_central_of_middle hk hF hI hG hv a hn l hl hH hJ hC hCI ha han hm hmb
        hA hB hD hdep s hs hsMid.1.le hsMid.2.le hx₀ hx₁ hv' hAfter₀
    apply Or.inr
    apply exterior_atomic_t13_central hk hG hv l hl hH hJ N hLink hBranch hm hmb hsMid ⟨hu₀,hu₁⟩
      ⟨hb₀,hb₁⟩ he hSstar hSM _ hAB
    apply hM.trans
    exact add_le_add le_rfl (by linarith only [he₀])
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)  ≤  degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a (ha v hvC) (degreeSpace G J (k+1)) hVJ
  let X := transitionX F v a
  let X₀ := transitionX₀ G D F v a k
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
  have hw := forestCentralNumerators_tail hk hF hI v a hn l hl hH hJ hLC hC hCI ha han hA hD hS e hSe hDe hAfter
  have HEnd := forest_outer_endpoint_F G hv l hl hH hJ N hLink hBranch k
  apply Or.inl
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

#print axioms independent_support_transition_reduction

end HTTrees.Exterior
