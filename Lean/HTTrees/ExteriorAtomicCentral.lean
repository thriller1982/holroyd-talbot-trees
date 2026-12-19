module

public import HTTrees.ExteriorAtomicHomologyCorrection
public import HTTrees.ExteriorAtomicTransitionCuts
public import HTTrees.ExteriorRankAtAddition

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

structure CentralNumerators where
  link : ℚ⟦X⟧
  branches : ℚ⟦X⟧
  linkHom : ℚ⟦X⟧
  afterHom : ℚ⟦X⟧

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

noncomputable def A := numeratorAtomicMass N.link k (k+2)
noncomputable def B := numeratorAtomicMass N.link (k+1) (k+1)
noncomputable def C := numeratorAtomicMass N.branches k (k+2)
noncomputable def D (s : ℚ) := numeratorAtomicMass N.link (k+2) k s +
  numeratorAtomicMass N.branches (k+1) (k+1) s
noncomputable def Et := numeratorAtomicMass N.linkHom k (k+2)
noncomputable def Eq := numeratorAtomicMass N.linkHom (k+1) (k+1)
noncomputable def P := numeratorAtomicMass N.afterHom (k+1) (k+2)

theorem Et_transport {s : ℚ} (hs : QuotaAdmissibleCut (k+1) (k+1) s ∨ s=1/3 ∨ s=2/3) :
    numeratorAtomicMass N.linkHom k (k+1) s=N.Et k s :=
  (transition_tE_reserve N.linkHom k hs).symm

theorem after_threshold :
    numeratorAtomicMass (N.link+X*N.link+X*N.branches-N.afterHom) (k+1) (k+1) (2/3) =
      (N.A k (2/3)-N.Et k (2/3))+(N.C k (2/3)-N.P k (2/3))+
        (N.B k (2/3)+N.Et k (2/3)) := by
  simp only [A,B,C,Et,P,numeratorAtomicMass_sub,numeratorAtomicMass_add,numeratorAtomicMass_X_mul]
  rw [← numeratorAtomicMass_reserve_failure_twoThirds N.link k (k+1) 1 (by omega),
    ← numeratorAtomicMass_reserve_failure_twoThirds N.branches k (k+1) 1 (by omega),
    ← numeratorAtomicMass_reserve_failure_twoThirds N.afterHom (k+1) (k+1) 1 le_rfl]
  ring

end CentralNumerators

variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def forestCentralNumerators (G : SimpleGraph V) (H J : Finset V)
    (l : List V) (a : V → CovectorField V) : CentralNumerators where
  link := geom (-1)*independenceSeries G J X
  branches := geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum
  linkHom := geom (-1)*ratSeries (homologySeries G J a)
  afterHom := geom (-1)*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a))

omit [Fintype V] in
theorem numeratorNormalize_independence (G : SimpleGraph V) (J : Finset V) (m : ℕ) :
    numeratorNormalize m (independenceSeries G J X) = forestH G J (m : ℤ) := by
  have E : ratioSubstQ (X : ℚ⟦X⟧) = ratio := PowerSeries.substAlgHom_X _
  simp [numeratorNormalize,forestH,scaleAt_nat,independenceSeries,E]

omit [Fintype V] in
theorem forest_q_mass_mono {G : SimpleGraph V} (hG : G.IsAcyclic)
    {J : Finset V} {k b : ℕ} (hm : MinRankOn G J (k+b+1)) :
    Monotone (numeratorAtomicMass (geom (-1)*independenceSeries G J X) k b) := by
  unfold numeratorAtomicMass
  rw [numeratorNormalize_geom_neg_mul,numeratorNormalize_independence]
  apply atomicQuotaMass_mono
  apply coeffNN_forestH hG
  simpa only [IsAdmissible,Int.toNat_natCast] using hm

theorem numeratorAtomicMass_list_sum {ι : Type*} (l : List ι)
    (f : ι → ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    numeratorAtomicMass (l.map f).sum k b s = (l.map (fun x => numeratorAtomicMass (f x) k b s)).sum := by
  induction l with
  | nil => simp [numeratorAtomicMass,numeratorNormalize,atomicQuotaMass]
  | cons x l ih => simp only [List.map_cons,List.sum_cons,numeratorAtomicMass_add,ih]

omit [Fintype V] in
theorem forest_branch_q_mass_mono {G : SimpleGraph V} (hG : G.IsAcyclic)
    (S : List (Finset V)) {k b : ℕ} (hm : ∀ J∈S,MinRankOn G J (k+b+1)) :
    Monotone (numeratorAtomicMass (geom (-1)*(S.map (fun J => independenceSeries G J X)).sum) k b) := by
  have E : ∀ l : List (Finset V), geom (-1)*(l.map (fun J => independenceSeries G J X)).sum =
      (l.map (fun J => geom (-1)*independenceSeries G J X)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]
  rw [E]
  intro s t hst
  rw [numeratorAtomicMass_list_sum,numeratorAtomicMass_list_sum]
  induction S with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (forest_q_mass_mono hG (hm x List.mem_cons_self) hst)
      (ih fun J hJ => hm J (List.mem_cons_of_mem _ hJ))

theorem forestCentralNumerators_after {G : SimpleGraph V} {D C : Finset V} {v : V}
    (hv : v∈D) (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (a a' : V → CovectorField V) (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (ha' : ∀ x∉insert v C,a' x=0) (han' : ∀ x∈insert v C,a' x≠0) :
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l a
    ratSeries (imageSeries G D a') = N.link+X*N.link+X*N.branches-N.afterHom := by
  have E := (independent_support_transition_homology hv hC hCI a a' ha han ha' han').2
  have H := congrArg ratSeries (independenceSeries_branch_split G (D.erase v) l hl hH)
  have castList (S : List (Finset V)) :
      ratSeries ((S.map (fun E => independenceSeries G E (X : ℤ⟦X⟧))).sum) =
        (S.map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum := by
    induction S with
    | nil => simp
    | cons E S ih => simp only [List.map_cons,List.sum_cons,map_add,ratSeries_independence,ih]
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  simp only [map_add,map_mul,HX,ratSeries_independence,castList,hJ] at H
  dsimp only [forestCentralNumerators]
  rw [ratSeries_exterior_image_defect,E,map_sub,independenceSeries_delete G D hv X,H]
  ring

variable {n : ℕ}

local notation "Vₙ" => Fin n

theorem ExteriorAmbient.forestImage_atomic_numerator (G : SimpleGraph Vₙ)
    (D : Finset Vₙ) (a : Vₙ → ℚ) (k b : ℕ) (s : ℚ) :
    (ExteriorAmbient.forestImage G D a).atomicCutMass k b s =
      numeratorAtomicMass (ratSeries (imageSeries G D (fun x => algebraMap ℚ (CovectorField Vₙ) (a x)))) k b s := by
  rw [ExteriorAmbient.atomicCutMass,ExteriorAmbient.forestImage_normalization,numeratorAtomicMass,numeratorNormalize_ratSeries]

theorem ExteriorAmbient.forestKernel_atomic_numerator (G : SimpleGraph Vₙ)
    (D : Finset Vₙ) (a : Vₙ → ℚ) (k b : ℕ) (s : ℚ) :
    (ExteriorAmbient.forestKernel G D a).atomicCutMass k b s =
      numeratorAtomicMass (ratSeries (cycleSeries G D (fun x => algebraMap ℚ (CovectorField Vₙ) (a x)))) k b s := by
  rw [ExteriorAmbient.atomicCutMass,ExteriorAmbient.forestKernel_normalization,numeratorAtomicMass,numeratorNormalize_ratSeries]

theorem forestCentralNumerators_C_identification {G : SimpleGraph Vₙ}
    {H J C : Finset Vₙ} (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J)
    (hLC : ∀ u∈l,u∉C) (hCI : Independent G C) (a : Vₙ → ℚ)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0) (k : ℕ) (s : ℚ) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let N := forestCentralNumerators G H J l aL
    (((branchDeletingDomains G H l).map (fun E =>
      (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+2) s)).sum) =
      N.C k s - N.P k s := by
  dsimp only [forestCentralNumerators,CentralNumerators.C,CentralNumerators.P]
  rw [← (transition_AB_C_atomic_mass l hl hH hJ hLC hCI
    (fun x => algebraMap ℚ (CovectorField Vₙ) (a x)) (by simpa using ha)
    (by simpa using han) k s).2.2.2]
  let S := branchDeletingDomains G H l
  let f (E : Finset Vₙ) := imageSeries G E (fun x => algebraMap ℚ (CovectorField Vₙ) (a x))
  have HE : ratSeries (S.map f).sum = (S.map (fun E => ratSeries (f E))).sum := by
    induction S with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,map_add,ih]
  change _ = numeratorAtomicMass (ratSeries (S.map f).sum) k (k+2) s
  rw [HE,numeratorAtomicMass_list_sum]
  simp only [f,ExteriorAmbient.forestImage_atomic_numerator]
  rfl

theorem forestCentralNumerators_middle_exists {G : SimpleGraph Vₙ} {D C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2)) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l aL
    let X₀ := transitionX₀ G D F v a k
    let V := transitionV F v a
    let x1 := ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ X₀ : ℕ) : ℚ)
    ∃ s, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X₀ : ℚ)≤N.B k s-N.Eq k s ∧
      x1≤N.C k s-N.P k s ∧
      (Module.finrank ℚ V : ℚ)≤N.B k (1-s)+N.Et k (1-s) := by
  let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
  let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l aL
  have haJ : ∀ x∉outsideClosed G D v,a x=0 := fun x hx => ha x (fun h => hx (hC h))
  have haH : ∀ x∉D.erase v,a x=0 := fun x hx => haJ x
    (fun h => hx (Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp h).2.1,(mem_outsideClosed.mp h).1⟩))
  have hLC : ∀ x∈l,x∉C := by
    intro x h hx
    have H := hC hx
    rw [← hJ] at H
    exact (Finset.mem_sdiff.mp H).2 (List.mem_toFinset.mpr h)
  obtain ⟨s,hs,hX,hx1,hV⟩ := exterior_transition_atomic_middle_cut hk hF hI v a hn true l hJ (Or.inl haJ)
    (fun _ => haH) (fun _ x hx => ha x (hLC x hx)) hA hB (by simpa [transitionBranchAmbient] using hdep)
  have HT (t : ℚ) := transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL
    (by simpa [aL] using ha) (by simpa [aL] using han) k t
  rw [ExteriorAmbient.forestImage_atomic_numerator,(HT s).2.2.1] at hX
  rw [ExteriorAmbient.forestKernel_atomic_numerator,(HT (1-s)).2.1] at hV
  have HE := N.Et_transport k (Or.inl hs.compl)
  change numeratorAtomicMass N.linkHom k (k+1) (1-s)=_ at HE
  simp only [transitionBranchAmbient,ite_true] at hx1
  rw [forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k s] at hx1
  exact ⟨s,hs,hX,hx1,hV.trans_eq (congrArg (N.B k (1-s) + ·) HE)⟩

/-- The concrete independent-support branch of (T7) and (T8), given the
first-large threshold and a central middle cut. -/
theorem exterior_atomic_central_of_middle {G : SimpleGraph Vₙ} {D C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (hG : G.IsAcyclic) {v : Vₙ} (hv : v∈D) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hm : MinRankOn G D (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G (D.erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (ExteriorAmbient.forestImage G E a).HasDepth (2*k+2)) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ (CovectorField Vₙ) (a' x)
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l aL
    let B₀ := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
    let D₀ := ExteriorAmbient.forestKernel G (D.erase v) a
    let e := max (B₀.cutError (k+1) (k+1)) (D₀.cutError (k+2) k)
    let X₀ := transitionX₀ G D F v a k
    let V := transitionV F v a
    let x1 := ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ X₀ : ℕ) : ℚ)
    ∀ s, QuotaAdmissibleCut (k+1) (k+1) s → 1/3≤s → s≤2/3 →
      (Module.finrank ℚ X₀ : ℚ)≤N.B k s-N.Eq k s →
      x1≤N.C k s-N.P k s →
      (Module.finrank ℚ V : ℚ)≤N.B k (1-s)+N.Et k (1-s) →
      numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
        (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      ∃ beta u, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧
        (F.card : ℚ)≤N.A k beta+N.D k (1-beta)+N.C k s+
          min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*e ∧
        (u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u) := by
  let J := outsideClosed G D v
  let H := D.erase v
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
  obtain ⟨⟨z,hz,hy,hwz⟩,_,u,t,hu,ht,hut,hU,hI',hwT⟩ :=
    exterior_transition_atomic_basic_cuts hk hF hI v a hn (Or.inl haJ) hA hB hD
  rw [HA] at hy
  rw [HD _ hz.compl] at hwz
  rw [HB _ hu] at hU
  rw [HI] at hI'
  have ht' : QuotaAdmissibleCut (k+2) k (1-t) := by
    simpa only [add_zero] using ht.compl.lift 1 0
  rw [HD _ ht'] at hwT
  have hwU := hwT.trans (add_le_add (dEqPMon (sub_le_sub_left hut 1)) le_rfl)
  let e := max (B₀.cutError (k+1) (k+1)) (D₀.cutError (k+2) k)
  have he : 0≤e := (B₀.cutError_nonneg (p:=k+1) (q:=k+1) (by omega)
    (by convert hB using 1; omega)).trans (le_max_left _ _)
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)≤degreeSpace G J (k+1) :=
    hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a (ha v hvC) (degreeSpace G J (k+1)) hVJ
  dsimp only
  intro s hs hs0 hs1 hx0 hx1 hv' hlarge
  change numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e < _ at hlarge
  rw [forestCentralNumerators_after hv l hl hH hJ hC hCI aL a'L haL hanL ha'L han'L,
    N.after_threshold] at hlarge
  have Hlarge := R.2.2.2.2
  have HM := R.1
  have HIU := R.2.1
  rw [show (fun z => a z+if z=v then 1 else 0) = a' from rfl, Hlarge] at hlarge
  push_cast at hlarge
  have Q := transition_central_cuts (N.A k) (N.B k) (N.C k) (N.D k) (N.Et k) (N.Eq k) (N.P k)
    aMon bEtMon cMon dEqPMon etMon eqMon pMon he hs0 hs1 hy hwz hx0 hx1 hv'
    hU hI' hwU (by exact_mod_cast HIU) hlarge
  refine ⟨max z u,u,Q.1,max_le hz.bounds.2 hu.bounds.2,hu.bounds.1,le_max_right _ _,?_,Q.2.2⟩
  rw [HM]
  push_cast
  exact Q.2.1

theorem forestCentralNumerators_large_threshold {G : SimpleGraph Vₙ} {H J C : Finset Vₙ}
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J)
    (hLC : ∀ u∈l,u∉C) (hC : C⊆J) (hCI : Independent G C) (a : Vₙ → ℚ)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0) (k : ℕ) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let N := forestCentralNumerators G H J l aL
    (ExteriorAmbient.forestImage G J a).atomicCutMass k (k+2) (2/3) +
      ((ExteriorAmbient.forestImage G H a).sup (ExteriorAmbient.forestKernel G J a)).atomicCutMass
        (k+1) (k+1) (2/3) =
      numeratorAtomicMass (N.link+X*N.link+X*N.branches-N.afterHom) (k+1) (k+1) (2/3) := by
  let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
  let N := forestCentralNumerators G H J l aL
  have E := transition_AB_C_atomic_mass l hl hH hJ hLC hCI aL
    (by simpa [aL] using ha) (by simpa [aL] using han) k (2/3)
  have ES := ExteriorAmbient.forestAmbientSum_atomic_branch l hl hH hLC hJ hC hCI a ha han k (k+1) (2/3)
  rw [show k+(k+1)+1=k+1+(k+1) by omega] at ES
  change ((ExteriorAmbient.forestImage G H a).sup (ExteriorAmbient.forestKernel G J a)).atomicCutMass
      (k+1) (k+1) (2/3) =
    (ExteriorAmbient.forestKernel G J a).atomicCutMass (k+1) (k+1) (2/3) +
      ((branchDeletingDomains G H l).map (fun E =>
        (ExteriorAmbient.forestImage G E a).atomicCutMass k (k+1) (2/3))).sum at ES
  have EB (T : Finset Vₙ) : (ExteriorAmbient.forestImage G T a).atomicCutMass k (k+1) (2/3) =
      (ExteriorAmbient.forestImage G T a).atomicCutMass k (k+2) (2/3) := by
    simp only [ExteriorAmbient.forestImage_atomic_numerator]
    exact (numeratorAtomicMass_reserve_failure_twoThirds _ k (k+1) 1 (by omega)).symm
  simp only [EB] at ES
  rw [forestCentralNumerators_C_identification l hl hH hJ hLC hCI a ha han k] at ES
  dsimp only
  rw [ES,ExteriorAmbient.forestImage_atomic_numerator,ExteriorAmbient.forestKernel_atomic_numerator,
    E.1,E.2.1,N.after_threshold]
  have HT := N.Et_transport k (s:=2/3) (Or.inr (Or.inr rfl))
  change numeratorAtomicMass N.linkHom k (k+1) (2/3) = _ at HT
  change N.A k (2/3)-N.Et k (2/3)+(N.B k (2/3)+numeratorAtomicMass N.linkHom k (k+1) (2/3)+
    (N.C k (2/3)-N.P k (2/3))) = _
  rw [HT]
  ring

theorem forestCentralNumerators_tail {G : SimpleGraph Vₙ} {D C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hLC : ∀ u∈l,u∉C) (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2)) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l aL
    let S := (ExteriorAmbient.forestImage G (D.erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G D v) a)
    let D₀ := ExteriorAmbient.forestKernel G (D.erase v) a
    S.HasDepth (2*k+2) →
    ∀ e, S.cutError (k+1) (k+1)≤e → D₀.cutError (k+2) k≤e →
    numeratorAtomicMass (N.link+X*N.link+X*N.branches-N.afterHom) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥(transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ) →
      (Module.finrank ℚ ↥(transitionW F v a) : ℚ)≤N.D k (1/3)+N.Eq k (1/3)+N.P k (1/3)+e := by
  dsimp only
  intro hS e he hDe hlarge
  obtain ⟨hX,_,_,hV⟩ := transition_space_memberships hF v a
  rw [← forestCentralNumerators_large_threshold l hl hH hJ hLC hC hCI a ha han k] at hlarge
  have E := exterior_transition_atomic_large_cut hk hF hI v a hn _ hS
    (sup_le_sup hX hV) hA hD he hDe hlarge
  rw [ExteriorAmbient.forestKernel_atomic_numerator,
    transition_D_atomic_mass l hl hH hJ _ k (Or.inr rfl)] at E
  exact E

#print axioms CentralNumerators.after_threshold
#print axioms forest_branch_q_mass_mono
#print axioms forestCentralNumerators_middle_exists
#print axioms exterior_atomic_central_of_middle
#print axioms forestCentralNumerators_large_threshold
#print axioms forestCentralNumerators_tail

end HTTrees.Exterior
