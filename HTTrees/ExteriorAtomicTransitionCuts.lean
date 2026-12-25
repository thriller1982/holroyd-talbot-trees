module

public import HTTrees.AtomicNearLexBound
public import HTTrees.ExteriorTransitionLargeCut
public import HTTrees.ExteriorOrderedBranchAmbient
public import HTTrees.ExteriorNormalizedBranchMeasures

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)
local notation "Aₙ" => covectorGround (Fin n) 0

theorem exterior_graded_atomic_near_cross_cut_admissible {p q : ℕ} (hp : 0<p) (hq : 0<q) (hn : p+q-1≤n)
    (U V : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (W Z : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hu : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i)
    (hv : ∀ i, scalarGroundSpan (Q:=Lₙ) (V.piece i)=Z.piece i)
    (hcU : ∀ b, U.contract b=contraction b) (hcV : ∀ b, V.contract b=contraction b)
    (hcW : ∀ b, W.contract b=contraction b) (hcZ : ∀ b, Z.contract b=contraction b)
    (hgW : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x)
    (hgZ : ∀ k x, x∈Z.piece k → projectDegree Lₙ k x=x)
    (hW : W.HasDepth Aₙ Finset.univ (p+q-1)) (hZ : Z.HasDepth Aₙ Finset.univ (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)}
    (hX : X≤U.piece p) (hY : Y≤V.piece q)
    (hrX : ∀ x∈X, projectDegree ℚ p x=x) (hrY : ∀ y∈Y, projectDegree ℚ q y=y)
    (hXY : WedgeZero X Y) :
    let A := shiftedNormalized (covectorGradedFaces W) (p+q-1)
    let B := shiftedNormalized (covectorGradedFaces Z) (p+q-1)
    ∃ s : ℚ, QuotaAdmissibleCut (p-1) (q-1) s ∧
      (Module.finrank ℚ X : ℚ)≤atomicQuotaMass A p (q-1) s+coeff 0 A*((p+q-1).choose p : ℚ) ∧
      (Module.finrank ℚ Y : ℚ)≤atomicQuotaMass B q (p-1) (1-s)+coeff 0 B*((p+q-1).choose q : ℚ) := by
  have HE := covectorGradedFaces_eq_rational U W hu
  have HF := covectorGradedFaces_eq_rational V Z hv
  obtain ⟨s,hs,hx,hy⟩ := shifted_atomicNearLex_count_admissible hp hq
    (HE.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction U hcU))
    (HE.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend W hcW hgW hn hW)
    (HF.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction V hcV))
    (HF.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend Z hcZ hgZ hn hZ)
    (HE.symm ▸ rationalGradedFaces_mono (hX.trans (le_iSup U.piece p)))
    (HF.symm ▸ rationalGradedFaces_mono (hY.trans (le_iSup V.piece q)))
    (rationalGradedFaces_shifted X) (rationalGradedFaces_shifted Y)
    (rationalGradedFaces_uniform p hrX) (rationalGradedFaces_uniform q hrY)
    (rationalGradedFaces_cross hXY)
  rw [rationalGradedFaces_card] at hx hy
  exact ⟨s,hs,hx,hy⟩

theorem exterior_graded_atomic_near_cross_cut {p q : ℕ} (hp : 0<p) (hq : 0<q) (hn : p+q-1≤n)
    (U V : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (W Z : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hu : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i)
    (hv : ∀ i, scalarGroundSpan (Q:=Lₙ) (V.piece i)=Z.piece i)
    (hcU : ∀ b, U.contract b=contraction b) (hcV : ∀ b, V.contract b=contraction b)
    (hcW : ∀ b, W.contract b=contraction b) (hcZ : ∀ b, Z.contract b=contraction b)
    (hgW : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x)
    (hgZ : ∀ k x, x∈Z.piece k → projectDegree Lₙ k x=x)
    (hW : W.HasDepth Aₙ Finset.univ (p+q-1)) (hZ : Z.HasDepth Aₙ Finset.univ (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)}
    (hX : X≤U.piece p) (hY : Y≤V.piece q)
    (hrX : ∀ x∈X, projectDegree ℚ p x=x) (hrY : ∀ y∈Y, projectDegree ℚ q y=y)
    (hXY : WedgeZero X Y) :
    let A := shiftedNormalized (covectorGradedFaces W) (p+q-1)
    let B := shiftedNormalized (covectorGradedFaces Z) (p+q-1)
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤atomicQuotaMass A p (q-1) s+coeff 0 A*((p+q-1).choose p : ℚ) ∧
      (Module.finrank ℚ Y : ℚ)≤atomicQuotaMass B q (p-1) (1-s)+coeff 0 B*((p+q-1).choose q : ℚ) := by
  obtain ⟨s,hs,hx,hy⟩ := exterior_graded_atomic_near_cross_cut_admissible hp hq hn U V W Z
    hu hv hcU hcV hcW hcZ hgW hgZ hW hZ hX hY hrX hrY hXY
  exact ⟨s,hs.bounds.1,hs.bounds.2,hx,hy⟩

namespace ExteriorAmbient

noncomputable def atomicCutMass (A : ExteriorAmbient n) (p q : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (A.normalization (p+q)) p q s

theorem atomicCutMass_eq_of_admissible (A : ExteriorAmbient n) {p q : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut p q s) : A.atomicCutMass p q s=A.cutMass p q s :=
  atomicQuotaMass_eq_at_admissible hs _

theorem atomicCutMass_mono (A : ExteriorAmbient n) {p q : ℕ} (hd : p+q≤n)
    (H : A.HasDepth (p+q)) : Monotone (A.atomicCutMass p q) :=
  atomicQuotaMass_mono (A.normalization_nonneg hd H) _ _

theorem atomic_cross_cut (A B : ExteriorAmbient n) {p q : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q≤n)
    (hA : A.HasDepth (p+q)) (hB : B.HasDepth (p+q))
    {X Y : Submodule ℚ (E ℚ Vₙ)} (hX : X≤A.rational.piece p) (hY : Y≤B.rational.piece q)
    (hXY : WedgeZero X Y) :
    ∃ s, QuotaAdmissibleCut p q s ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass p q s ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass q p (1-s) := by
  obtain ⟨s,hs,hx,hy⟩ := A.cross_cut B hp hq hd hA hB hX hY hXY
  exact ⟨s,hs,by rwa [A.atomicCutMass_eq_of_admissible hs],
    by rwa [B.atomicCutMass_eq_of_admissible hs.compl]⟩

theorem atomic_near_cross_cut_admissible (A B : ExteriorAmbient n) {p q : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q-1≤n)
    (hA : A.HasDepth (p+q-1)) (hB : B.HasDepth (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)} (hX : X≤A.rational.piece p) (hY : Y≤B.rational.piece q)
    (hXY : WedgeZero X Y) :
    ∃ s : ℚ, QuotaAdmissibleCut (p-1) (q-1) s ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass p (q-1) s+A.cutError p (q-1) ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass q (p-1) (1-s)+B.cutError q (p-1) := by
  obtain ⟨s,hs,hx,hy⟩ := exterior_graded_atomic_near_cross_cut_admissible hp hq hd A.rational B.rational
    A.extended B.extended A.scalar B.scalar A.rationalContract B.rationalContract A.extendedContract
    B.extendedContract A.extendedGrade B.extendedGrade hA hB hX hY
    (fun x hx => A.rationalGrade p x (hX hx)) (fun y hy => B.rationalGrade q y (hY hy)) hXY
  exact ⟨s,hs,by simpa only [atomicCutMass,cutError,normalization,show p+(q-1)=p+q-1 by omega] using hx,
    by simpa only [atomicCutMass,cutError,normalization,show q+(p-1)=p+q-1 by omega] using hy⟩

theorem atomic_near_cross_cut (A B : ExteriorAmbient n) {p q : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q-1≤n)
    (hA : A.HasDepth (p+q-1)) (hB : B.HasDepth (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)} (hX : X≤A.rational.piece p) (hY : Y≤B.rational.piece q)
    (hXY : WedgeZero X Y) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass p (q-1) s+A.cutError p (q-1) ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass q (p-1) (1-s)+B.cutError q (p-1) := by
  obtain ⟨s,hs,hx,hy⟩ := A.atomic_near_cross_cut_admissible B hp hq hd hA hB hX hY hXY
  exact ⟨s,hs.bounds.1,hs.bounds.2,hx,hy⟩

theorem atomic_branch_cross_cut (A B : ExteriorAmbient n) {k : ℕ} (hk : 0<k) (hn : 2*k+2≤n)
    (hA : A.HasDepth (2*k+2)) (hB : B.HasDepth (2*k+2))
    {X Y : Submodule ℚ (E ℚ Vₙ)}
    (hX : X≤A.rational.piece k) (hY : Y≤B.rational.piece (k+1)) (h : WedgeZero X Y) :
    ∃ s : ℚ, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X : ℚ)≤A.atomicCutMass k (k+2) s ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass (k+1) (k+1) (1-s) := by
  obtain ⟨s,hs,hx,hy⟩ := A.cross_cut B hk (by omega : 0<k+1) (by omega)
    (A.depth_mono (by omega) hA) (B.depth_mono (by omega) hB) hX hY h
  have E := A.admissible_cutMass_add_failures hs 1
  have E' := B.admissible_cutMass_add_failures hs.compl 1
  have HS : QuotaAdmissibleCut k (k+2) s := by simpa only [add_zero] using hs.lift 0 1
  have HS' : QuotaAdmissibleCut (k+1) (k+1) (1-s) := by simpa only [add_zero] using hs.compl.lift 0 1
  exact ⟨s,by simpa only [add_zero] using hs.lift 1 0,by rwa [A.atomicCutMass_eq_of_admissible HS,E],
    by rwa [B.atomicCutMass_eq_of_admissible HS',E']⟩

end ExteriorAmbient

theorem joint_atomic_branch_cut {k : ℕ} (hk : 0<k) (hn : 2*k+2≤n)
    (A B : ExteriorAmbient n) (hA : A.HasDepth (2*k+2)) (hB : B.HasDepth (2*k+2))
    {X₀ Y : Submodule ℚ (E ℚ (Fin n))}
    (hX₀ : X₀≤A.rational.piece (k+1)) (hY : Y≤B.rational.piece (k+1))
    (hXY : WedgeZero X₀ Y)
    (L : List (Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n))
    (hL : ∀ C∈L, C.1≤C.2.rational.piece k ∧ C.2.HasDepth (2*k+2) ∧ WedgeZero C.1 Y) :
    ∃ s : ℚ, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.atomicCutMass (k+1) (k+1) s ∧
      (branchRankSum L : ℚ)≤
        (L.map (fun C => C.2.atomicCutMass k (k+2) s)).sum ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass (k+1) (k+1) (1-s) := by
  have hadd : k+1+(k+1)=2*k+2 := by omega
  have hAc := A.atomicCutMass_mono (p:=k+1) (q:=k+1) (by omega) (hadd.symm ▸ hA)
  have hsummono (L' : List (Submodule ℚ (E ℚ (Fin n)) × ExteriorAmbient n))
      (hL' : ∀ C∈L',C.2.HasDepth (2*k+2)) :
      Monotone (fun s => (L'.map (fun C => C.2.atomicCutMass k (k+2) s)).sum) := by
    intro s t hst
    induction L' with
    | nil => simp
    | cons C L' ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (C.2.atomicCutMass_mono (by omega)
        ((show k+(k+2)=2*k+2 by omega).symm ▸ hL' C List.mem_cons_self) hst)
        (ih (fun u hu => hL' u (List.mem_cons_of_mem _ hu)))
  induction L with
  | nil =>
    obtain ⟨s,hs,hxs,hys⟩ := A.atomic_cross_cut B (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
      (hadd.symm ▸ hA) (hadd.symm ▸ hB) hX₀ hY hXY
    exact ⟨s,hs,hxs,by simp [branchRankSum],hys⟩
  | cons C L ih =>
    obtain ⟨s,hs,hxs,hLs,hys⟩ := ih (fun i hi => hL i (List.mem_cons_of_mem _ hi))
    obtain ⟨hC,hCd,hCy⟩ := hL C List.mem_cons_self
    obtain ⟨t,ht,hxt,hyt⟩ := C.2.atomic_branch_cross_cut B hk hn hCd hB hC hY hCy
    let u := max s t
    have huS : s≤u := le_max_left _ _
    have huT : t≤u := le_max_right _ _
    refine ⟨u,?_,hxs.trans (hAc huS),?_,?_⟩
    · rcases le_total s t with H | H
      · simpa only [u,max_eq_right H] using ht
      · simpa only [u,max_eq_left H] using hs
    · simp only [branchRankSum,List.map_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add (hxt.trans (C.2.atomicCutMass_mono (by omega)
        ((show k+(k+2)=2*k+2 by omega).symm ▸ hCd) huT))
        (hLs.trans (hsummono L (fun i hi => (hL i (List.mem_cons_of_mem _ hi)).2.1) huS))
    · rcases le_total s t with H | H
      · simpa only [u,max_eq_right H] using hyt
      · simpa only [u,max_eq_left H] using hys

theorem exterior_transition_atomic_basic_cuts {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (hX₀ : (∀ x∉outsideClosed G D v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
        (degreeSpace G (outsideClosed G D v) (k+2)))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2)) :
    let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
    let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
    let DD := ExteriorAmbient.forestKernel G (D.erase v) a
    let X₀ := transitionX₀ G D F v a k
    let V := transitionV F v a
    let W := transitionW F v a
    let Y := transitionY F v a
    let U := X₀⊔V
    let I := X₀⊓V
    let e := max (B.cutError (k+1) (k+1)) (DD.cutError (k+2) k)
    (∃ z, QuotaAdmissibleCut k (k+2) z ∧
      (Module.finrank ℚ Y : ℚ)≤A.atomicCutMass k (k+2) z ∧
      (Module.finrank ℚ W : ℚ)≤DD.atomicCutMass (k+2) k (1-z)) ∧
    (∃ s, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.atomicCutMass (k+1) (k+1) s ∧
      (Module.finrank ℚ V : ℚ)≤B.atomicCutMass (k+1) (k+1) (1-s)) ∧
    (∃ u v' : ℚ, QuotaAdmissibleCut (k+1) (k+1) u ∧
      QuotaAdmissibleCut k (k+1) v' ∧ u≤v' ∧
      (Module.finrank ℚ U : ℚ)≤B.atomicCutMass (k+1) (k+1) u+e ∧
      (Module.finrank ℚ I : ℚ)≤A.atomicCutMass (k+1) (k+1) (1-u) ∧
      (Module.finrank ℚ W : ℚ)≤DD.atomicCutMass (k+2) k (1-v')+e) := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
  let DD := ExteriorAmbient.forestKernel G (D.erase v) a
  let X₀ := transitionX₀ G D F v a k
  let V := transitionV F v a
  let W := transitionW F v a
  let Y := transitionY F v a
  let U := X₀⊔V
  let I := X₀⊓V
  let e := max (B.cutError (k+1) (k+1)) (DD.cutError (k+2) k)
  obtain ⟨hX,hY,hW,hV⟩ := transition_space_memberships hF v a
  obtain ⟨hYW,hXV,hXW,hUI⟩ := transition_wedge_relations hF hI v a
  have mn : k+(k+2)≤n := by omega
  have m1 : k+1+(k+1)=2*k+2 := by omega
  have m2 : k+(k+2)=2*k+2 := by omega
  have m4 : k+1+(k+2)-1=2*k+2 := by omega
  have hX₀A : X₀≤A.rational.piece (k+1) := transitionX₀_le_image hF v a hX₀
  have hX₀B : X₀≤B.rational.piece (k+1) := hX₀A.trans
    (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz) (contraction_sq_eq_zero a))
  have hUB : U≤B.rational.piece (k+1) := sup_le hX₀B hV
  have hIA : I≤A.rational.piece (k+1) := inf_le_left.trans hX₀A
  have hUW : WedgeZero U W := wedgeZero_mono hXW
    (sup_le_sup (inf_le_left : X₀≤transitionX F v a) le_rfl) le_rfl
  have zCuts := A.atomic_cross_cut DD hk (by omega : 0<k+2) mn
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  have sCuts := A.atomic_cross_cut B (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
    (m1.symm ▸ hA) (m1.symm ▸ hB) hX₀A hV (wedgeZero_mono hXV inf_le_left le_rfl)
  obtain ⟨u,hu,HU,HI⟩ := B.atomic_cross_cut A (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
    (m1.symm ▸ hB) (m1.symm ▸ hA) hUB hIA hUI
  obtain ⟨v',hv',HV,HW⟩ := B.atomic_near_cross_cut_admissible DD (by omega : 0<k+1) (by omega : 0<k+2)
    (by omega) (m4.symm ▸ hB) (m4.symm ▸ hD) hUB hW hUW
  rw [show k+2-1=k+1 by omega] at HV
  rw [show k+1-1=k by omega] at HW
  have hBE := B.cutError_nonneg (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hB)
  have he : 0≤e := hBE.trans (le_max_left _ _)
  have mA := A.atomicCutMass_mono (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hA)
  have hvb : QuotaAdmissibleCut k (k+1) v' := by
    simpa only [show k+1-1=k by omega,show k+2-1=k+1 by omega] using hv'
  refine ⟨zCuts,sCuts,min u v',v',?_,hvb,min_le_right _ _,?_,?_,?_⟩
  · rcases le_total u v' with h|h
    · simpa only [min_eq_left h] using hu
    · simpa only [min_eq_right h,add_zero] using hvb.lift 1 0
  · rcases le_total u v' with he' | he'
    · rw [min_eq_left he']
      linarith
    · rw [min_eq_right he']
      exact HV.trans (add_le_add le_rfl (le_max_left _ _))
  · exact HI.trans (mA (sub_le_sub_left (min_le_left _ _) _))
  · exact HW.trans (add_le_add le_rfl (le_max_right _ _))

theorem exterior_transition_atomic_middle_cut {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n) (imageCase : Bool)
    (l : List Vₙ)
    (hLJ : D.erase v \ l.toFinset = outsideClosed G D v)
    (hX₀ : (∀ x∉outsideClosed G D v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
        (degreeSpace G (outsideClosed G D v) (k+2)))
    (ha : imageCase=true → ∀ u∉D.erase v, a u=0)
    (haL : imageCase=true → ∀ u∈l, a u=0)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (transitionBranchAmbient G a imageCase E).HasDepth (2*k+2)) :
    let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
    let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
    let X := transitionX F v a
    let X₀ := transitionX₀ G D F v a k
    let Y := transitionV F v a
    ∃ s : ℚ, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.atomicCutMass (k+1) (k+1) s ∧
      ((Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) : ℚ)≤
        ((branchDeletingDomains G (D.erase v) l).map (fun E =>
          (transitionBranchAmbient G a imageCase E).atomicCutMass k (k+2) s)).sum ∧
      (Module.finrank ℚ Y : ℚ)≤B.atomicCutMass (k+1) (k+1) (1-s) := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
  let X := transitionX F v a
  let X₀ := transitionX₀ G D F v a k
  let Y := transitionV F v a
  let H := D.erase v
  let J := outsideClosed G D v
  let P := transitionBranchPairs G X a imageCase k H l
  obtain ⟨hX,_,_,hY⟩ := transition_space_memberships hF v a
  obtain ⟨_,hXY,_,_⟩ := transition_wedge_relations hF hI v a
  have hP := transition_branch_pairs_valid G (D:=H) (H:=H) (J:=J) le_rfl X Y k a imageCase l
    hXY (hY.trans inf_le_left) (by rw [hLJ]) hX ha haL hdep
  obtain ⟨s,hs,hsX,hSum,hsY⟩ := joint_atomic_branch_cut hk hn A B hA hB
    (transitionX₀_le_image hF v a hX₀) hY (wedgeZero_mono hXY inf_le_left le_rfl) P hP
  have hXR : X ⊓ degreeSpace G H (k+1) = X := inf_eq_left.mpr
    (hX.trans (contraction_map_degree_le G H a (k+1)))
  have rank := branchPieces_rank_split G X k H l
  rw [hXR,hLJ] at rank
  have HL : P.map Prod.fst = branchPieces G X k H l :=
    transitionBranchPairs_map_fst G X a imageCase k H l
  have HR : P.map Prod.snd = (branchDeletingDomains G H l).map (transitionBranchAmbient G a imageCase) :=
    transitionBranchPairs_map_snd G X a imageCase k H l
  have HS (f : ExteriorAmbient n → ℚ) :
      P.map (fun C => f C.2) = (branchDeletingDomains G H l).map (fun E => f (transitionBranchAmbient G a imageCase E)) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) HR
  have HT (f : Submodule ℚ (E ℚ (Fin n)) → ℕ) :
      P.map (fun C => f C.1) = (branchPieces G X k H l).map f := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) HL
  rw [branchRankSum, HT (fun S => Module.finrank ℚ ↥S), HS (fun C => C.atomicCutMass k (k+2) s)] at hSum
  have eqRank : (Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) =
      ((branchPieces G X k H l).map (fun S : Submodule ℚ (E ℚ (Fin n)) => Module.finrank ℚ ↥S)).sum := by
    change Module.finrank ℚ X = _ + Module.finrank ℚ X₀ at rank
    omega
  refine ⟨s,hs,hsX,?_,hsY⟩
  change ((Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) : ℚ)≤
    ((branchDeletingDomains G H l).map (fun E =>
      (transitionBranchAmbient G a imageCase E).atomicCutMass k (k+2) s)).sum
  rw [eqRank]
  exact hSum

theorem exterior_transition_atomic_large_cut {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (S : ExteriorAmbient n) (hS : S.HasDepth (2*k+2))
    (hSV : transitionX F v a ⊔ transitionV F v a ≤ S.rational.piece (k+1))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    {e : ℚ} (hSe : S.cutError (k+1) (k+1)≤e)
    (hDe : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+2) k≤e)
    (hlarge : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).atomicCutMass k (k+2) (2/3) +
      S.atomicCutMass (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
    (Module.finrank ℚ (transitionW F v a) : ℚ)≤
      (ExteriorAmbient.forestKernel G (D.erase v) a).atomicCutMass (k+2) k (1/3)+e := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B := ExteriorAmbient.forestKernel G (D.erase v) a
  have m1 : k+1+(k+1)=2*k+2 := by omega
  have m2 : k+(k+2)=2*k+2 := by omega
  have m3 : k+2+k=2*k+2 := by omega
  have m4 : k+1+(k+2)-1=2*k+2 := by omega
  obtain ⟨_,hY,hW,_⟩ := transition_space_memberships hF v a
  obtain ⟨hYW,_,hSVW,_⟩ := transition_wedge_relations hF hI v a
  obtain ⟨z,_,hy,hw⟩ := A.atomic_cross_cut B hk (by omega : 0<k+2) (by omega)
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  obtain ⟨u,_,_,hx,hwu⟩ := S.atomic_near_cross_cut B (by omega : 0<k+1) (by omega : 0<k+2) (by omega)
    (m4.symm ▸ hS) (m4.symm ▸ hD) hSV hW hSVW
  rw [show k+2-1=k+1 by omega] at hx
  rw [show k+1-1=k by omega] at hwu
  have he := (S.cutError_nonneg (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hS)).trans hSe
  exact transition_large_cut_comparison (A.atomicCutMass k (k+2)) (B.atomicCutMass (k+2) k)
    (S.atomicCutMass (k+1) (k+1))
    (A.atomicCutMass_mono (by omega) (m2.symm ▸ hA)) (B.atomicCutMass_mono (by omega) (m3.symm ▸ hD))
    (S.atomicCutMass_mono (by omega) (m1.symm ▸ hS)) he hy hw
    (hx.trans (add_le_add le_rfl hSe)) (hwu.trans (add_le_add le_rfl hDe)) hlarge

#print axioms exterior_transition_atomic_basic_cuts
#print axioms exterior_transition_atomic_middle_cut
#print axioms exterior_transition_atomic_large_cut

end HTTrees.Exterior
