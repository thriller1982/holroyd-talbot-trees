module

public import HTTrees.ExteriorAtomicCentral
public import HTTrees.ExteriorTransitionVanishing

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem numeratorAtomicMass_congr_prefix {P Q : ℚ⟦X⟧} {k : ℕ}
    (h : ∀ i≤k, coeff i P=coeff i Q) (b : ℕ) (s : ℚ) :
    numeratorAtomicMass P k b s=numeratorAtomicMass Q k b s := by
  apply atomicQuotaMass_congr _ b s
  intro i hi
  rw [numeratorNormalize,numeratorNormalize,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [ratioSubstQ_coeff_congr_prefix p.2 (fun j hj => h j (by
    have := Finset.mem_antidiagonal.mp hp
    omega))]

theorem coeff_mul_congr_prefix (Z : ℚ⟦X⟧) {P Q : ℚ⟦X⟧} {k : ℕ}
    (h : ∀ i≤k, coeff i P=coeff i Q) (i : ℕ) (hi : i≤k) :
    coeff i (Z*P)=coeff i (Z*Q) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]

variable {V L : Type*} [LinearOrder V] [Fintype V] [Field L] [CharZero L]

theorem coeff_ratSeries_homology_eq_zero {G : SimpleGraph V} {D : Finset V}
    {a : V → L} {i : ℕ}
    (h : ExactAt (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1))) :
    coeff i (ratSeries (homologySeries G D a))=0 := by
  haveI := (exactAt_iff_subsingleton (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1))).mp h
  simp [ratSeries,coeff_map,homologySeries,Module.finrank_zero_of_subsingleton]

theorem atomic_image_eq_q_independence_of_exact_prefix {G : SimpleGraph V} {D : Finset V}
    {a : V → L} {k : ℕ}
    (h : ∀ i≤k, ExactAt (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1)))
    (b : ℕ) (s : ℚ) :
    numeratorAtomicMass (ratSeries (imageSeries G D a)) k b s =
      numeratorAtomicMass (geom (-1)*independenceSeries G D X) k b s := by
  rw [ratSeries_exterior_image_defect]
  apply numeratorAtomicMass_congr_prefix _ b s
  apply coeff_mul_congr_prefix
  intro i hi
  rw [map_sub,coeff_ratSeries_homology_eq_zero (h i hi),sub_zero]

theorem atomic_kernel_eq_q_independence_of_exact_prefix {G : SimpleGraph V} {D : Finset V}
    {a : V → L} {k : ℕ}
    (h : ∀ i<k, ExactAt (contraction a) (degreeSpace G D i) (degreeSpace G D (i+1)))
    (b : ℕ) (s : ℚ) :
    numeratorAtomicMass (ratSeries (cycleSeries G D a)) k b s =
      numeratorAtomicMass (geom (-1)*independenceSeries G D X) k b s := by
  rw [ratSeries_exterior_cycle_defect]
  apply numeratorAtomicMass_congr_prefix _ b s
  apply coeff_mul_congr_prefix
  intro i hi
  rw [map_add]
  cases i with
  | zero => rw [coeff_zero_X_mul,add_zero]
  | succ i => rw [coeff_succ_X_mul,coeff_ratSeries_homology_eq_zero (h i (by omega)),add_zero]

noncomputable def forestPostorderNumerators (G : SimpleGraph V) (H J : Finset V)
    (l : List V) : CentralNumerators where
  link := geom (-1)*independenceSeries G J X
  branches := geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum
  linkHom := 0
  afterHom := 0

theorem rat_independenceSeries_branch_split {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) :
    independenceSeries G H (X : ℚ⟦X⟧) = independenceSeries G J X +
      X*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum := by
  have H := congrArg ratSeries (independenceSeries_branch_split G H l hl hH)
  have castList (S : List (Finset V)) :
      ratSeries ((S.map (fun E => independenceSeries G E (X : ℤ⟦X⟧))).sum) =
        (S.map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum := by
    induction S with
    | nil => simp
    | cons E S ih => simp only [List.map_cons,List.sum_cons,map_add,ratSeries_independence,ih]
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  simpa only [map_add,map_mul,HX,ratSeries_independence,castList,hJ] using H

theorem forestPostorderNumerators_D {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L) (k : ℕ)
    (hex : ∀ i≤k+1, ExactAt (contraction a) (degreeSpace G H i) (degreeSpace G H (i+1)))
    {s : ℚ} (hs : QuotaAdmissibleCut (k+2) k s ∨ s=1/3) :
    numeratorAtomicMass (ratSeries (cycleSeries G H a)) (k+2) k s =
      (forestPostorderNumerators G H J l).D k s := by
  rw [atomic_kernel_eq_q_independence_of_exact_prefix (fun i hi => hex i (by omega)),
    rat_independenceSeries_branch_split l hl hH hJ,mul_add,mul_left_comm _ X,
    numeratorAtomicMass_add,numeratorAtomicMass_X_mul]
  dsimp only [forestPostorderNumerators,CentralNumerators.D]
  congr 1
  rcases hs with h|rfl
  · exact (numeratorAtomicMass_reserve_failure h (by omega) _ 1).symm
  · exact (numeratorAtomicMass_reserve_failure_third _ (k+1) k 1 le_rfl).symm

theorem forestPostorderNumerators_after {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v) (a' : V → L) (k : ℕ)
    (hex : ∀ i≤k+1, ExactAt (contraction a') (degreeSpace G D i) (degreeSpace G D (i+1))) :
    let N := forestPostorderNumerators G (D.erase v) (outsideClosed G D v) l
    numeratorAtomicMass (ratSeries (imageSeries G D a')) (k+1) (k+1) (2/3) =
      N.A k (2/3)+N.B k (2/3)+N.C k (2/3) := by
  let N := forestPostorderNumerators G (D.erase v) (outsideClosed G D v) l
  have H : geom (-1)*independenceSeries G D X = N.link+X*N.link+X*N.branches-N.afterHom := by
    rw [independenceSeries_delete G D hv X,rat_independenceSeries_branch_split l hl hH hJ]
    dsimp only [N,forestPostorderNumerators]
    ring
  dsimp only
  rw [atomic_image_eq_q_independence_of_exact_prefix hex,H,N.after_threshold]
  simp [N,CentralNumerators.Et,CentralNumerators.P,forestPostorderNumerators,
    numeratorAtomicMass,numeratorNormalize,atomicQuotaMass]
  ring

theorem forestPostorderNumerators_C {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (a : V → L) (k : ℕ) (s : ℚ)
    (hex : ∀ E∈branchDeletingDomains G H l, ∀ i<k,
      ExactAt (contraction a) (degreeSpace G E i) (degreeSpace G E (i+1))) :
    ((branchDeletingDomains G H l).map (fun E =>
      numeratorAtomicMass (ratSeries (cycleSeries G E a)) k (k+2) s)).sum =
        (forestPostorderNumerators G H J l).C k s := by
  dsimp only [forestPostorderNumerators,CentralNumerators.C]
  let S := branchDeletingDomains G H l
  have E : ∀ S' : List (Finset V), geom (-1)*(S'.map (fun T => independenceSeries G T X)).sum =
      (S'.map (fun T => geom (-1)*independenceSeries G T X)).sum := by
    intro S'
    induction S' with
    | nil => simp
    | cons x L ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  rw [E,numeratorAtomicMass_list_sum]
  congr 1
  apply List.map_congr_left
  intro T hT
  exact atomic_kernel_eq_q_independence_of_exact_prefix (hex T hT) (k+2) s

theorem numeratorAtomicMass_zero (k b : ℕ) (s : ℚ) : numeratorAtomicMass 0 k b s=0 := by
  simp [numeratorAtomicMass,numeratorNormalize,atomicQuotaMass]

theorem forestPostorderNumerators_corrections (G : SimpleGraph V) (H J : Finset V)
    (l : List V) (k : ℕ) :
    (forestPostorderNumerators G H J l).Et k = 0 ∧
    (forestPostorderNumerators G H J l).Eq k = 0 ∧
    (forestPostorderNumerators G H J l).P k = 0 := by
  refine ⟨?_,?_,?_⟩ <;> funext s <;>
    simp [forestPostorderNumerators,CentralNumerators.Et,CentralNumerators.Eq,CentralNumerators.P,numeratorAtomicMass_zero]

variable {n : ℕ}
local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1400000 in
theorem exterior_atomic_postorder_central {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (hG : G.IsAcyclic) {v : Vₙ} (hv : v∈D) (a : Vₙ → ℚ) (ha : a v=0) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hm : MinRankOn G D (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G (D.erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (ExteriorAmbient.forestKernel G E a).HasDepth (2*k+2))
    (hX₀ : ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
      (degreeSpace G (outsideClosed G D v) (k+2))) :
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    let H := D.erase v
    let J := outsideClosed G D v
    let N := forestPostorderNumerators G H J l
    let B₀ := ExteriorAmbient.forestKernel G J a
    let D₀ := ExteriorAmbient.forestKernel G H a
    let e := max (B₀.cutError (k+1) (k+1)) (D₀.cutError (k+2) k)
    (∀ i≤k+1, ExactAt (contraction aL) (degreeSpace G J i) (degreeSpace G J (i+1))) →
    (∀ i≤k+1, ExactAt (contraction aL) (degreeSpace G H i) (degreeSpace G H (i+1))) →
    (∀ E∈branchDeletingDomains G H l, ∀ i<k,
      ExactAt (contraction aL) (degreeSpace G E i) (degreeSpace G E (i+1))) →
    (∀ i≤k+1, ExactAt (contraction a'L) (degreeSpace G D i) (degreeSpace G D (i+1))) →
    numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
    ∃ s, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ (transitionX₀ G D F v a k) : ℚ)≤N.B k s ∧
      ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ (transitionX₀ G D F v a k) : ℕ) : ℚ)≤N.C k s ∧
      (Module.finrank ℚ (transitionV F v a) : ℚ)≤N.B k (1-s) ∧
      (1/3≤s → s≤2/3 → ∃ beta u, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧
        (F.card : ℚ)≤N.A k beta+N.D k (1-beta)+N.C k s+
          min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*e ∧
        (u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u)) := by
  let J := outsideClosed G D v
  let H := D.erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestPostorderNumerators G H J l
  let A₀ := ExteriorAmbient.forestImage G J a
  let B₀ := ExteriorAmbient.forestKernel G J a
  let D₀ := ExteriorAmbient.forestKernel G H a
  let e := max (B₀.cutError (k+1) (k+1)) (D₀.cutError (k+2) k)
  dsimp only
  intro hexJ hexH hexB hexD hlarge
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have aMon : Monotone (N.A k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have bMon : Monotone (N.B k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have cMon : Monotone (N.C k) := forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega)
  have dMon : Monotone (N.D k) := by
    intro s t hst
    exact add_le_add (forest_q_mass_mono hG (by convert hmJ using 1; omega) hst)
      (forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega) hst)
  have HA (s : ℚ) : A₀.atomicCutMass k (k+2) s=N.A k s := by
    rw [ExteriorAmbient.forestImage_atomic_numerator]
    exact atomic_image_eq_q_independence_of_exact_prefix (fun i hi => hexJ i (by omega)) (k+2) s
  have HB (s : ℚ) : B₀.atomicCutMass (k+1) (k+1) s=N.B k s := by
    rw [ExteriorAmbient.forestKernel_atomic_numerator]
    exact atomic_kernel_eq_q_independence_of_exact_prefix (fun i hi => hexJ i hi.le) (k+1) s
  have HI (s : ℚ) : A₀.atomicCutMass (k+1) (k+1) s=N.B k s := by
    rw [ExteriorAmbient.forestImage_atomic_numerator]
    exact atomic_image_eq_q_independence_of_exact_prefix hexJ (k+1) s
  have HD (s : ℚ) (hs : QuotaAdmissibleCut (k+2) k s) :
      D₀.atomicCutMass (k+2) k s=N.D k s := by
    rw [ExteriorAmbient.forestKernel_atomic_numerator]
    exact forestPostorderNumerators_D l hl hH hJ aL k hexH (Or.inl hs)
  have HC (s : ℚ) : ((branchDeletingDomains G H l).map (fun E =>
      (ExteriorAmbient.forestKernel G E a).atomicCutMass k (k+2) s)).sum = N.C k s := by
    simp only [ExteriorAmbient.forestKernel_atomic_numerator]
    exact forestPostorderNumerators_C (J:=J) l aL k s hexB
  obtain ⟨s,hs,hx0,hx1,hv'⟩ := exterior_transition_atomic_middle_cut hk hF hI v a hn false l hJ
    (Or.inr hX₀) (by simp) (by simp) hA hB (by simpa [transitionBranchAmbient] using hdep)
  simp only [transitionBranchAmbient,Bool.false_eq_true,ite_false] at hx1
  rw [HI] at hx0
  rw [HB] at hv'
  rw [HC] at hx1
  refine ⟨s,hs,hx0,hx1,hv',?_⟩
  intro hs0 hs1
  obtain ⟨⟨z,hz,hy,hwz⟩,_,u,t,hu,ht,hut,hU,hI',hwT⟩ :=
    exterior_transition_atomic_basic_cuts hk hF hI v a hn (Or.inr hX₀) hA hB hD
  rw [HA] at hy
  rw [HD _ hz.compl] at hwz
  rw [HB] at hU
  rw [HI] at hI'
  have ht' : QuotaAdmissibleCut (k+2) k (1-t) := by simpa only [add_zero] using ht.compl.lift 1 0
  rw [HD _ ht'] at hwT
  have hwU := hwT.trans (add_le_add (dMon (sub_le_sub_left hut 1)) le_rfl)
  have he : 0≤e := (B₀.cutError_nonneg (p:=k+1) (q:=k+1) (by omega)
    (by convert hB using 1; omega)).trans (le_max_left _ _)
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)≤degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a ha (degreeSpace G J (k+1)) hVJ
  change numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e < _ at hlarge
  rw [forestPostorderNumerators_after hv l hl hH hJ a'L k hexD] at hlarge
  have Hlarge := R.2.2.2.2
  have HM := R.1
  have HIU := R.2.1
  rw [show (fun z => a z+if z=v then 1 else 0) = a' from rfl, Hlarge] at hlarge
  push_cast at hlarge
  change N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+e <
    (Module.finrank ℚ (transitionY F v a) : ℚ) +
    ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ (transitionX₀ G D F v a k) : ℕ) : ℚ) +
    (Module.finrank ℚ ↥(transitionX₀ G D F v a k ⊔ transitionV F v a) : ℚ) at hlarge
  have Q := transition_central_cuts (N.A k) (N.B k) (N.C k) (N.D k) 0 0 0
    (by simpa using aMon) (by simpa using bMon) (by simpa using cMon) (by simpa using dMon)
    (monotone_const) (monotone_const) (monotone_const) he hs0 hs1
    (by simpa using hy) (by simpa using hwz) (by simpa using hx0) (by simpa using hx1)
    (by simpa using hv') (by simpa using hU) (by simpa using hI') (by simpa using hwU)
    (by exact_mod_cast HIU) (by
      simp only [Pi.zero_apply,sub_zero,add_zero]
      rw [add_right_comm (N.A k (2/3)) (N.C k (2/3)) (N.B k (2/3))]
      exact hlarge)
  refine ⟨max z u,u,Q.1,max_le hz.bounds.2 hu.bounds.2,hu.bounds.1,le_max_right _ _,?_,Q.2.2⟩
  rw [HM]
  push_cast
  exact Q.2.1

#print axioms atomic_image_eq_q_independence_of_exact_prefix
#print axioms atomic_kernel_eq_q_independence_of_exact_prefix
#print axioms forestPostorderNumerators_D
#print axioms forestPostorderNumerators_after
#print axioms forestPostorderNumerators_C
#print axioms exterior_atomic_postorder_central

end HTTrees.Exterior
