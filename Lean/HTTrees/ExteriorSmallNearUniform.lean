module

public import HTTrees.ExteriorRefinedNearCross
public import HTTrees.ForestIndependentCounts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem choose_le_add_both (n k t : ℕ) :
    n.choose k≤(n+t).choose (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem continuedBadCount_opposed_le {k J : ℕ} (hJ : 0<J) (s : ℚ) :
    continuedBadCount (n:=2*k+2) (k+1) J s≤(2*k+2).choose k := by
  have E := continuedBadCount_le_choose (n:=2*k+2) (k:=k+1) (I:=J) (by omega) s
  by_cases h : J≤k+1
  · rw [if_pos h] at E
    have H := choose_le_add_both (2*k+2-J) (k+1-J) (J-1)
    rw [show 2*k+2-J+(J-1)=2*k+1 by omega,show k+1-J+(J-1)=k by omega] at H
    exact E.trans (H.trans (Nat.choose_le_choose k (by omega)))
  · rw [if_neg h] at E
    exact E.trans (Nat.zero_le _)

theorem refinedNearError_individual {a b x y e : ℚ} (h : RefinedNearError a b x y)
    (aE : a+1≤e) (bE : b+1≤e) : x≤e ∧ y≤e := by
  have E : max a b+1≤e := by
    rcases le_total a b with hab | hba
    · rwa [max_eq_right hab]
    · rwa [max_eq_left hba]
  exact ⟨(le_max_right 0 x).trans ((le_max_left _ _).trans (h.1.trans E)),
    (le_max_right 0 y).trans ((le_max_right _ _).trans (h.1.trans E))⟩

theorem ExteriorAmbient.atomic_near_cross_cut_small_error {n : ℕ} (A B : ExteriorAmbient n)
    {k J : ℕ} (hn : 2*k+2≤n) (hJ0 : 0<J) (hJ : J≤k+2)
    (hA : A.HasDepth (2*k+2)) (hB : B.HasDepth (2*k+2))
    (hA0 : (∅ : Finset ℕ)∈covectorGradedFaces A.extended)
    (hB0 : (∅ : Finset ℕ)∈covectorGradedFaces B.extended)
    {X Y : Submodule ℚ (E ℚ (Fin n))}
    (hX : X≤A.rational.piece (k+1)) (hY : Y≤B.rational.piece (k+2))
    (hXY : WedgeZero X Y)
    (hY0 : 1≤coeff 1 (B.normalization (2*k+2)))
    (hYm : ∀ i, i+1<J → coeff (i+1) (B.normalization (2*k+2))≤
      coeff (i+1+1) (B.normalization (2*k+2))) :
    let e : ℚ := ((2*k+2).choose k : ℚ)+1
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass (k+1) (k+1) s+e ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass (k+2) k (1-s)+e := by
  have eq : k+(k+1)+1=2*k+2 := by omega
  obtain ⟨s,h0,h1,h⟩ := A.refined_atomic_near_cross_cut B (k:=k) (b:=k+1) (I:=0) (J:=J)
    (eq.symm ▸ hn) (by omega) (by omega) (eq.symm ▸ hA) (eq.symm ▸ hB) hA0 hB0 hX hY hXY
    (by omega) (fun _ => by rwa [eq]) (by omega) (fun i hi => by rw [eq]; exact hYm i hi)
  rw [eq] at h
  have bx : (continuedBadCount (n:=2*k+2) k 0 s : ℚ)≤(2*k+2).choose k := by
    exact_mod_cast (by
      have E := continuedBadCount_le_choose (n:=2*k+2) (k:=k) (I:=0) (by omega) s
      simpa only [Nat.zero_le,if_true,Nat.sub_zero] using E :
      continuedBadCount (n:=2*k+2) k 0 s≤(2*k+2).choose k)
  have by' : (continuedBadCount (n:=2*k+2) (k+1) J (1-s) : ℚ)≤(2*k+2).choose k := by
    exact_mod_cast continuedBadCount_opposed_le (k:=k) hJ0 (1-s)
  obtain ⟨hx,hy⟩ := refinedNearError_individual h (add_le_add bx le_rfl) (add_le_add by' le_rfl)
  exact ⟨s,h0,h1,by linarith only [hx],by linarith only [hy]⟩

theorem covectorGradedFaces_hasEmpty_of_nonempty {n : ℕ} (A : ExteriorAmbient n)
    (h : (covectorGradedFaces A.extended).Nonempty) :
    (∅ : Finset ℕ)∈covectorGradedFaces A.extended := by
  obtain ⟨S,hS⟩ := h
  have H := covectorGradedFaces_eq_rational A.rational A.extended A.scalar
  have E : DownwardFaces (covectorGradedFaces A.extended) :=
    H.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction A.rational A.rationalContract)
  exact E S hS (Finset.empty_subset _)

theorem ExteriorAmbient.forestKernel_hasEmpty {n : ℕ} (G : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (a : Fin n→ℚ) :
    (∅ : Finset ℕ)∈covectorGradedFaces (ExteriorAmbient.forestKernel G D a).extended := by
  let A := ExteriorAmbient.forestKernel G D a
  apply covectorGradedFaces_hasEmpty_of_nonempty A
  rw [covectorGradedFaces_eq_rational A.rational A.extended A.scalar]
  have R : CycleSpace (contraction a) (degreeSpace G D 0)≤⨆ i,A.rational.piece i :=
    le_iSup (fun i => A.rational.piece i) 0
  have E : (rationalGradedFaces (CycleSpace (contraction a) (degreeSpace G D 0))).card=1 := by
    rw [rationalGradedFaces_card,degreeZero_cycleSpace,finrank_degreeSpace,degreeFaces_zero_card]
  obtain ⟨S,hS⟩ := Finset.card_pos.mp (show 0<(rationalGradedFaces (CycleSpace (contraction a) (degreeSpace G D 0))).card by omega)
  exact ⟨S,rationalGradedFaces_mono R hS⟩

#print axioms ExteriorAmbient.atomic_near_cross_cut_small_error
#print axioms ExteriorAmbient.forestKernel_hasEmpty

end HTTrees.Exterior
