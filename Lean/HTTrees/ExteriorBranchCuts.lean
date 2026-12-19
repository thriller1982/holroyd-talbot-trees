module

public import HTTrees.ExteriorTransitionCuts
public import HTTrees.ExteriorBranchMeasureSeries

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

namespace ExteriorAmbient

theorem admissible_cutMass_add_failures (A : ExteriorAmbient n) {p q : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut p q s) (c : ℕ) :
    A.cutMass p (q+c) s = A.cutMass p q s := by
  unfold cutMass normalization
  rw [show p+(q+c)=p+q+c by omega,shiftedNormalized_shift_depth]
  have H := hs.mass_transport (a:=0) (c:=c)
    ((1-X)^c*shiftedNormalized (covectorGradedFaces A.extended) (p+q))
    (shiftedNormalized (covectorGradedFaces A.extended) (p+q))
    (by
      intro i _ j _
      simpa only [add_zero] using
        (quotaWeight_add_depth (shiftedNormalized (covectorGradedFaces A.extended) (p+q)) i j c))
  simpa only [add_zero] using H

theorem branch_cross_cut (A B : ExteriorAmbient n) {k : ℕ} (hk : 0<k) (hn : 2*k+2≤n)
    (hA : A.HasDepth (2*k+2)) (hB : B.HasDepth (2*k+2))
    {X Y : Submodule ℚ (E ℚ (Fin n))}
    (hX : X≤A.rational.piece k) (hY : Y≤B.rational.piece (k+1)) (h : WedgeZero X Y) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤A.cutMass k (k+2) s ∧
      (Module.finrank ℚ Y : ℚ)≤B.cutMass (k+1) (k+1) (1-s) := by
  obtain ⟨s,hs,hx,hy⟩ := A.cross_cut B hk (by omega : 0<k+1) (by omega)
    (A.depth_mono (by omega) hA) (B.depth_mono (by omega) hB) hX hY h
  have E := A.admissible_cutMass_add_failures hs 1
  have E' := B.admissible_cutMass_add_failures hs.compl 1
  exact ⟨s,hs.bounds.1,hs.bounds.2,by rwa [E],by rwa [E']⟩

end ExteriorAmbient

noncomputable def branchRankSum (L : List (Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n)) : ℕ :=
  (L.map (fun (C : Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n) => Module.finrank ℚ ↥(C.1))).sum

/-- Select the largest branch cut and the link cut. The opposite-side
constraint at the selected cut is one of the original constraints. -/
theorem joint_branch_cut {k : ℕ} (hk : 0<k) (hn : 2*k+2≤n)
    (A B : ExteriorAmbient n) (hA : A.HasDepth (2*k+2)) (hB : B.HasDepth (2*k+2))
    {X₀ Y : Submodule ℚ (E ℚ (Fin n))}
    (hX₀ : X₀≤A.rational.piece (k+1)) (hY : Y≤B.rational.piece (k+1))
    (hXY : WedgeZero X₀ Y)
    (L : List (Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n))
    (hL : ∀ C∈L, C.1≤C.2.rational.piece k ∧ C.2.HasDepth (2*k+2) ∧ WedgeZero C.1 Y) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.cutMass (k+1) (k+1) s ∧
      (branchRankSum L : ℚ)≤
        (L.map (fun C => C.2.cutMass k (k+2) s)).sum ∧
      (Module.finrank ℚ Y : ℚ)≤B.cutMass (k+1) (k+1) (1-s) := by
  have hadd : k+1+(k+1)=2*k+2 := by omega
  have hAc := A.cutMass_mono (p:=k+1) (q:=k+1) (by omega) (hadd.symm ▸ hA)
  have hsummono (L' : List (Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n))
      (hL' : ∀ C∈L',C.2.HasDepth (2*k+2)) :
      Monotone (fun s => (L'.map (fun C => C.2.cutMass k (k+2) s)).sum) := by
    intro s t hst
    induction L' with
    | nil => simp
    | cons C L' ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (C.2.cutMass_mono (by omega)
        ((show k+(k+2)=2*k+2 by omega).symm ▸ hL' C List.mem_cons_self) hst)
        (ih (fun u hu => hL' u (List.mem_cons_of_mem _ hu)))
  induction L with
  | nil =>
    obtain ⟨s,hs,hxs,hys⟩ := A.cross_cut B (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
      (hadd.symm ▸ hA) (hadd.symm ▸ hB) hX₀ hY hXY
    exact ⟨s,hs.bounds.1,hs.bounds.2,hxs,by simp [branchRankSum],hys⟩
  | cons C L ih =>
    obtain ⟨s,hs0,hs1,hxs,hLs,hys⟩ := ih (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    obtain ⟨hC,hCd,hCy⟩ := hL C List.mem_cons_self
    obtain ⟨t,ht0,ht1,hxt,hyt⟩ := C.2.branch_cross_cut B hk hn hCd hB hC hY hCy
    let u := max s t
    have huS : s≤u := le_max_left _ _
    have huT : t≤u := le_max_right _ _
    refine ⟨u,hs0.trans huS,max_le hs1 ht1,hxs.trans (hAc huS),?_,?_⟩
    · simp only [branchRankSum,List.map_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add (hxt.trans (C.2.cutMass_mono (by omega)
        ((show k+(k+2)=2*k+2 by omega).symm ▸ hCd) huT))
        (hLs.trans (hsummono L (fun i hi => (hL i (List.mem_cons_of_mem _ hi)).2.1) huS))
    · rcases le_total s t with H | H
      · simpa only [u,max_eq_right H] using hyt
      · simpa only [u,max_eq_left H] using hys

#print axioms ExteriorAmbient.branch_cross_cut
#print axioms joint_branch_cut

end HTTrees.Exterior
