module

public import HTTrees.TreeSmallPostorderWeights
public import HTTrees.TreeSmallCentralCore
public import HTTrees.ExteriorSmallExactCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1500000 in
theorem exterior_tree_small_central_postorder {G : SimpleGraph Vₙ} 
    {F : Finset (Finset Vₙ)} {k I : ℕ} (hk : 2≤k) (hk' : k≤19) (hn' : 4*(k+2)≤n) (hI' : I=0 ∨ I=2)
    (hF : ∀ t∈F,t∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (hTree : G.IsTree) {v : Vₙ} (hv : v∈(Finset.univ : Finset Vₙ)) (a : Vₙ → ℚ) (ha : a v=0) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hM : I=2 → (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X)
    (hm : MinRankOn G (Finset.univ : Finset Vₙ) (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G ((Finset.univ : Finset Vₙ).erase v) l,
      (ExteriorAmbient.forestKernel G E a).HasDepth (2*k+2))
    (hX₀ : ExactAt (contraction a) (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+1))
      (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (k+2))) :
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    let H := (Finset.univ : Finset Vₙ).erase v
    have hG := hTree.isAcyclic
  have hG := hTree.isAcyclic
  let J := outsideClosed G (Finset.univ : Finset Vₙ) v
    let N := forestPostorderNumerators G H J l
    let B₀ := ExteriorAmbient.forestKernel G J a
    let D₀ := ExteriorAmbient.forestKernel G H a
    let e := smallNearError k
    (∀ i≤k+1, ExactAt (contraction aL) (degreeSpace G J i) (degreeSpace G J (i+1))) →
    (∀ i≤k+1, ExactAt (contraction aL) (degreeSpace G H i) (degreeSpace G H (i+1))) →
    (∀ E∈branchDeletingDomains G H l, ∀ i<k,
      ExactAt (contraction aL) (degreeSpace G E i) (degreeSpace G E (i+1))) →
    (∀ i≤k+1, ExactAt (contraction a'L) (degreeSpace G (Finset.univ : Finset Vₙ) i) (degreeSpace G (Finset.univ : Finset Vₙ) (i+1))) →
    numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
    ∃ s, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ (transitionX₀ G (Finset.univ : Finset Vₙ) F v a k) : ℚ)≤N.B k s ∧
      ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ (transitionX₀ G (Finset.univ : Finset Vₙ) F v a k) : ℕ) : ℚ)≤N.C k s ∧
      (Module.finrank ℚ (transitionV F v a) : ℚ)≤N.B k (1-s) ∧
      (1/3≤s → s≤2/3 → ∃ beta u, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧
        (F.card : ℚ)≤N.A k beta+N.D k (1-beta)+N.C k s+
          min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+smallRefinedBudget k I ∧
        (u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u)) := by
  have hG := hTree.isAcyclic
  let J := outsideClosed G (Finset.univ : Finset Vₙ) v
  let H := (Finset.univ : Finset Vₙ).erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestPostorderNumerators G H J l
  let A₀ := ExteriorAmbient.forestImage G J a
  let B₀ := ExteriorAmbient.forestKernel G J a
  let D₀ := ExteriorAmbient.forestKernel G H a
  let e := smallNearError k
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
  obtain ⟨s,hs,hx0,hx1,hv'⟩ := exterior_transition_atomic_middle_cut (by omega : 0<k) hF hI v a hn false l hJ
    (Or.inr hX₀) (by simp) (by simp) hA hB (by simpa [transitionBranchAmbient] using hdep)
  simp only [transitionBranchAmbient,Bool.false_eq_true,ite_false] at hx1
  rw [HI] at hx0
  rw [HB] at hv'
  rw [HC] at hx1
  refine ⟨s,hs,hx0,hx1,hv',?_⟩
  intro hs0 hs1
  obtain ⟨⟨z,hz,hy,hwz⟩,⟨u₀,hu₀,hU,hIu⟩,hUR,hWR,hUW⟩ :=
    exterior_transition_atomic_exact_cuts (by omega : 0<k) hF hI v a hn (Or.inr hX₀) hA hB hD
  rw [HA] at hy
  rw [HD _ hz.compl] at hwz
  rw [HB] at hU
  rw [HI] at hIu
  have hm' : IsAdmissible G Finset.univ (2*((k+2 : ℕ) : ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2 : ℕ) : ℤ)).toNat
    rw [show (2*((k+2 : ℕ) : ℤ)).toNat=2*k+4 by omega]
    exact hm
  let JJ := if k=2 then 2 else 3
  have eB := tree_small_postorder_delete_coefficients hTree hk hn' v a hexH
  have eA : (0<I → 1≤coeff 1 (B₀.normalization (2*k+2))) ∧
      (∀ i, i+1<I → coeff (i+1) (B₀.normalization (2*k+2))≤coeff (i+1+1) (B₀.normalization (2*k+2))) := by
    rcases hI' with rfl | rfl
    · exact ⟨by omega,by omega⟩
    · have h := tree_small_postorder_link_coefficients hTree hk hk' hn' hm' v (hM rfl) a hexJ
      exact ⟨fun _ => h.1,fun i hi => by
        have eq : i=0 := by omega
        subst i
        exact h.2.1⟩
  have h4 (hk2 : k=2) (hI2 : I=2) :
      coeff 0 (B₀.normalization (2*k+2))=1 ∧ 4≤coeff 1 (B₀.normalization (2*k+2)) := by
    refine ⟨shiftedNormalized_coeff_zero _ (ExteriorAmbient.forestKernel_hasEmpty G _ a),?_⟩
    exact (tree_small_postorder_link_coefficients hTree hk hk' hn' hm' v (hM hI2) a hexJ).2.2 hk2
  have eq : k+(k+1)+1=2*k+2 := by omega
  have near := B₀.refined_atomic_near_cross_cut D₀ (k:=k) (b:=k+1) (I:=I) (J:=JJ)
    (eq.symm ▸ (show 2*k+2≤n by omega)) (by omega) (by dsimp [JJ]; split <;> omega)
    (eq.symm ▸ hB) (eq.symm ▸ hD) (ExteriorAmbient.forestKernel_hasEmpty G _ a)
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) hUR hWR hUW
    (by rw [eq]; exact eA.1) (fun _ => by rw [eq]; exact eB.1)
    (by rw [eq]; exact eA.2) (by rw [eq]; exact eB.2)
  rw [eq] at near
  have Z := forestPostorderNumerators_corrections G H J l k
  change N.Et k=0 ∧ N.Eq k=0 ∧ N.P k=0 at Z
  have tB (s : ℚ) (s0 : 0≤s) (s1 : s≤1) : B₀.atomicCutMass (k+1) (k+1) s≤N.B k s+N.Et k s := by
    rw [HB,Z.1,Pi.zero_apply,add_zero]
  have tD (s : ℚ) (s0 : 0≤s) (s1 : s≤1) : D₀.atomicCutMass (k+2) k s≤N.D k s+N.Eq k s+N.P k s := by
    rw [Z.2.1,Z.2.2,Pi.zero_apply,add_zero,add_zero,ExteriorAmbient.forestKernel_atomic_numerator]
    exact forestPostorderNumerators_D_le hG l hl hH hJ aL k hmJ hmb hexH s0 s1
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)≤degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a ha (degreeSpace G J (k+1)) hVJ
  change numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a'L)) (k+1) (k+1) (2/3)+e < _ at hlarge
  rw [forestPostorderNumerators_after hv l hl hH hJ a'L k hexD] at hlarge
  have Hlarge := R.2.2.2.2
  have HM := R.1
  have HIU := R.2.1
  rw [show (fun z => a z+if z=v then 1 else 0) = a' from rfl, Hlarge] at hlarge
  push_cast at hlarge
  change N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+e <
    (Module.finrank ℚ (transitionY F v a) : ℚ) +
    ((Module.finrank ℚ (transitionX F v a)-Module.finrank ℚ (transitionX₀ G (Finset.univ : Finset Vₙ) F v a k) : ℕ) : ℚ) +
    (Module.finrank ℚ ↥(transitionX₀ G (Finset.univ : Finset Vₙ) F v a k ⊔ transitionV F v a) : ℚ) at hlarge
  obtain ⟨beta,u,b0,b1,u0,ub,Q,T⟩ := exterior_tree_small_t7_core hk hI' hn B₀ D₀ hB hUR near h4 N
    (by simpa only [Z.1,Pi.zero_apply,sub_zero] using aMon)
    (by simpa only [Z.1,Pi.zero_apply,add_zero] using bMon)
    (by simpa only [Z.2.2,Pi.zero_apply,sub_zero] using cMon)
    (by simpa only [Z.2.1,Pi.zero_apply,sub_zero] using bMon)
    (by rw [Z.1]; exact monotone_const) (by rw [Z.2.1]; exact monotone_const)
    (by rw [Z.2.2]; exact monotone_const)
    (by simpa only [Z.2.1,Z.2.2,Pi.zero_apply,add_zero] using dMon) tB tD
    hs0 hs1 hz.bounds.2 hu₀.bounds.1
    (by simpa only [Z.1,Pi.zero_apply,sub_zero] using hy)
    (by simpa only [Z.2.1,Z.2.2,Pi.zero_apply,add_zero] using hwz)
    (by simpa only [Z.2.1,Pi.zero_apply,sub_zero] using hx0)
    (by simpa only [Z.2.2,Pi.zero_apply,sub_zero] using hx1)
    (by simpa only [Z.1,Pi.zero_apply,add_zero] using hv')
    (by simpa only [Z.1,Pi.zero_apply,add_zero] using hU)
    (by simpa only [Z.2.1,Pi.zero_apply,sub_zero] using hIu) (by exact_mod_cast HIU)
    (by simpa only [Z.1,Z.2.2,Pi.zero_apply,sub_zero,add_zero,add_right_comm (N.A k (2/3)) (N.B k (2/3)) (N.C k (2/3))] using hlarge)
  refine ⟨beta,u,b0,b1,u0,ub,?_,T⟩
  rw [HM]
  push_cast
  exact Q

#print axioms exterior_tree_small_central_postorder

end HTTrees.Exterior
