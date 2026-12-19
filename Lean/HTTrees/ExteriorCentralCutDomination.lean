module

public import HTTrees.ExteriorAtomicNumeratorDomination
public import HTTrees.ExteriorAtomicInterpolation
public import HTTrees.ExteriorAtomicPostorder

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem forestPostorderNumerators_D_le {G : SimpleGraph V} (hG : G.IsAcyclic)
    {H J : Finset V} (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J)
    (a : V → CovectorField V) (k : ℕ)
    (hmJ : MinRankOn G J (2*k+3))
    (hmB : ∀ E∈branchDeletingDomains G H l,MinRankOn G E (2*k+3))
    (hex : ∀ i≤k+1, ExactAt (contraction a) (degreeSpace G H i) (degreeSpace G H (i+1)))
    {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    numeratorAtomicMass (ratSeries (cycleSeries G H a)) (k+2) k s ≤
      (forestPostorderNumerators G H J l).D k s := by
  let N := forestPostorderNumerators G H J l
  have E := (forest_atomic_transition_coeffNN hG l N rfl rfl (2*k+2)
    hmJ hmB).2
  rw [atomic_kernel_eq_q_independence_of_exact_prefix (fun i hi => hex i (by omega)),
    rat_independenceSeries_branch_split l hl hH hJ,mul_add,mul_left_comm _ X,
    numeratorAtomicMass_add,numeratorAtomicMass_X_mul]
  change numeratorAtomicMass N.link (k+2) k s+numeratorAtomicMass N.branches (k+1) k s≤N.D k s
  apply add_le_add le_rfl
  exact numeratorAtomicMass_reserve_failure_le N.branches (k+1) k 1
    (by intro i hi; rw [show k+1+k+1=2*k+2 by omega]; exact E i) hs0 hs1

theorem forestCentralNumerators_B_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {H J C : Finset (Fin n)} (l : List (Fin n))
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (hLC : ∀ x∈l,x∉C)
    (hCI : Independent G C) (a : Fin n→ℚ)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    {k : ℕ} (hmJ : MinRankOn G J (2*k+3)) {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    let N := forestCentralNumerators G H J l (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))
    (ExteriorAmbient.forestKernel G J a).atomicCutMass (k+1) (k+1) s≤N.B k s+N.Et k s := by
  let aL := fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)
  let N := forestCentralNumerators G H J l aL
  rw [ExteriorAmbient.forestKernel_atomic_numerator]
  have K := (transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL
    (by simpa [aL] using ha) (by simpa [aL] using han) k s).2.1
  change _ ≤ N.B k s+N.Et k s
  rw [K]
  apply add_le_add le_rfl
  exact numeratorAtomicMass_reserve_failure_le N.linkHom k (k+1) 1 (by
    intro i hi
    change 0≤coeff i (numeratorNormalize (k+(k+1)+1) (geom (-1)*ratSeries (homologySeries G J aL)))
    rw [numeratorNormalize_geom_neg_mul,numeratorNormalize_ratSeries,show k+(k+1)+1+1=2*k+3 by omega]
    exact forestHomology_normalized_prefix_nonneg hG (A:=J) le_rfl hmJ
      hmJ.le_domain_card hCI aL (by simpa [aL] using ha) (fun x hx => by
        simpa [aL] using han x (Finset.mem_inter.mp hx).2) (by omega)) hs0 hs1

theorem forestCentralNumerators_D_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D C : Finset (Fin n)} {v : Fin n} (hv : v∈D) (l : List (Fin n))
    (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v) (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hCJ : C⊆outsideClosed G D v) (hCI : Independent G C)
    (a a' : Fin n→ℚ) (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (ha' : ∀ x∉insert v C,a' x=0) (han' : ∀ x∈insert v C,a' x≠0)
    {k : ℕ} (hm : MinRankOn G D (2*k+4))
    (hmB : ∀ E∈branchDeletingDomains G (D.erase v) l,MinRankOn G E (2*k+3))
    {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l
      (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))
    (ExteriorAmbient.forestKernel G (D.erase v) a).atomicCutMass (k+2) k s≤N.D k s+N.Eq k s+N.P k s := by
  let J := outsideClosed G D v
  let aL := fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)
  let a'L := fun x => algebraMap ℚ (CovectorField (Fin n)) (a' x)
  let N := forestCentralNumerators G (D.erase v) J l aL
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have hB := (forest_atomic_transition_coeffNN hG l N rfl rfl (2*k+2)
    hmJ hmB).2
  have haL : ∀ x∉C,aL x=0 := by simpa [aL] using ha
  have hanL : ∀ x∈C,aL x≠0 := by simpa [aL] using han
  have ha'L : ∀ x∉insert v C,a'L x=0 := by simpa [a'L] using ha'
  have han'L : ∀ x∈insert v C,a'L x≠0 := by simpa [a'L] using han'
  have hE (i : ℕ) (hi : i≤k+1) : 0≤coeff i (numeratorNormalize (2*k+2) N.linkHom) := by
    change 0≤coeff i (numeratorNormalize (2*k+2) (geom (-1)*ratSeries (homologySeries G J aL)))
    rw [numeratorNormalize_geom_neg_mul,numeratorNormalize_ratSeries,show 2*k+2+1=2*k+3 by omega]
    exact forestHomology_normalized_prefix_nonneg hG (A:=J) le_rfl hmJ hmJ.le_domain_card
      hCI aL haL (fun x hx => hanL x (Finset.mem_inter.mp hx).2) (by omega)
  have hP (i : ℕ) (hi : i≤k+1) : 0≤coeff i (numeratorNormalize (2*k+3) N.afterHom) := by
    change 0≤coeff i (numeratorNormalize (2*k+3)
      (geom (-1)*(ratSeries (homologySeries G (D.erase v) aL)-ratSeries (homologySeries G J aL))))
    rw [← map_sub,← (independent_support_transition_homology hv hCJ hCI aL a'L haL hanL ha'L han'L).2,
      numeratorNormalize_geom_neg_mul,numeratorNormalize_ratSeries,show 2*k+3+1=2*k+4 by omega]
    exact forestHomology_normalized_prefix_nonneg hG (A:=D) le_rfl hm hm.le_domain_card
      (independent_insert_iff.mpr ⟨hCI,fun x hx => (mem_outsideClosed.mp (hCJ hx)).2.2⟩) a'L ha'L
      (fun x hx => han'L x (Finset.mem_inter.mp hx).2) (by omega)
  rw [ExteriorAmbient.forestKernel_atomic_numerator]
  exact transition_D_atomic_mass_le l hl hH hJ aL k hs0 hs1 (fun i _ => hB i) hE hP

#print axioms forestCentralNumerators_D_le
#print axioms forestCentralNumerators_B_le
#print axioms forestPostorderNumerators_D_le

end HTTrees.Exterior
