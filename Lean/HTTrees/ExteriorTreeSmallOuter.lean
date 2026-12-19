module

public import HTTrees.TreeSmallPostorderWeights
public import HTTrees.TreeSmallSharpCuts
public import HTTrees.ExteriorAtomicOuter

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1500000 in
theorem exterior_tree_transition_small_large_cut_of_weights {G : SimpleGraph (Fin n)}
    {F : Finset (Finset (Fin n))} {k : ℕ} (hk : 2≤k)
    (hF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2)) (hI : Intersecting F)
    (v : Fin n) (a : Fin n→ℚ) (hn : 4*(k+2)≤n)
    (S : ExteriorAmbient n) (hS : S.HasDepth (2*k+2))
    (hS0 : (∅ : Finset ℕ)∈covectorGradedFaces S.extended)
    (hSV : transitionX F v a ⊔ transitionV F v a ≤ S.rational.piece (k+1))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).HasDepth (2*k+2))
    {J : ℕ} (hJ0 : 0<J) (hJ : J≤k+2)
    (hW0 : 1≤coeff 1 ((ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).normalization (2*k+2)))
    (hWm : ∀ i, i+1<J →
      coeff (i+1) ((ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).normalization (2*k+2))≤
      coeff (i+1+1) ((ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).normalization (2*k+2)))
    (hlarge : (ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a).atomicCutMass k (k+2) (2/3) +
      S.atomicCutMass (k+1) (k+1) (2/3)+smallNearError k <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
    (Module.finrank ℚ (transitionW F v a) : ℚ)≤
      (ExteriorAmbient.forestKernel G (Finset.univ.erase v) a).atomicCutMass (k+2) k (1/3)+smallNearError k := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G Finset.univ v) a
  let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
  have m1 : k+1+(k+1)=2*k+2 := by omega
  have m2 : k+(k+2)=2*k+2 := by omega
  have m3 : k+2+k=2*k+2 := by omega
  obtain ⟨_,hY,hW,_⟩ := transition_space_memberships hF v a
  obtain ⟨hYW,_,hSVW,_⟩ := transition_wedge_relations hF hI v a
  obtain ⟨z,_,hy,hw⟩ := A.atomic_cross_cut B (by omega : 0<k) (by omega : 0<k+2) (by omega)
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  obtain ⟨u,_,_,hx,hwu⟩ := S.atomic_near_cross_cut_small_error B (by omega) hJ0 hJ hS hD hS0
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) hSV hW hSVW hW0 hWm
  have he : 0≤smallNearError k := by unfold smallNearError; positivity
  exact transition_large_cut_comparison (A.atomicCutMass k (k+2)) (B.atomicCutMass (k+2) k)
    (S.atomicCutMass (k+1) (k+1))
    (A.atomicCutMass_mono (by omega) (m2.symm ▸ hA)) (B.atomicCutMass_mono (by omega) (m3.symm ▸ hD))
    (S.atomicCutMass_mono (by omega) (m1.symm ▸ hS)) he hy hw hx hwu hlarge

theorem forestCentralNumerators_small_tail {G : SimpleGraph Vₙ} {C : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 2≤k) (hG : G.IsTree) (hn' : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*k+4))
    (hF : ∀ t∈F,t∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hLC : ∀ u∈l,u∉C) (hC : C⊆outsideClosed G (Finset.univ : Finset Vₙ) v) (hCI : Independent G C)
    (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2)) :
    let aL := fun x => algebraMap ℚ (CovectorField Vₙ) (a x)
    let N := forestCentralNumerators G ((Finset.univ : Finset Vₙ).erase v) (outsideClosed G (Finset.univ : Finset Vₙ) v) l aL
    let S := (ExteriorAmbient.forestImage G ((Finset.univ : Finset Vₙ).erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G (Finset.univ : Finset Vₙ) v) a)
    let D₀ := ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a
    S.HasDepth (2*k+2) →
    let e := smallNearError k
    
    numeratorAtomicMass (N.link+X*N.link+X*N.branches-N.afterHom) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥(transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ) →
      (Module.finrank ℚ ↥(transitionW F v a) : ℚ)≤N.D k (1/3)+N.Eq k (1/3)+N.P k (1/3)+e := by
  dsimp only
  intro hS hlarge
  obtain ⟨hX,_,_,hV⟩ := transition_space_memberships hF v a
  rw [← forestCentralNumerators_large_threshold l hl hH hJ hLC hC hCI a ha han k] at hlarge
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have E := exterior_tree_transition_small_large_cut hG hk hF hI v a hn' hm' hCI ha
    (fun x hx => han x (Finset.mem_inter.mp hx).2) _ hS
    (ExteriorAmbient.forestKernel_sup_hasEmpty _ G _ a) (sup_le_sup hX hV) hA hD hlarge
  rw [ExteriorAmbient.forestKernel_atomic_numerator,
    transition_D_atomic_mass l hl hH hJ _ k (Or.inr rfl)] at E
  exact E

theorem forest_postorder_small_tail {G : SimpleGraph Vₙ}  {v : Vₙ}
    (hv : v∈(Finset.univ : Finset Vₙ)) {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 2≤k) (hG : G.IsTree) (hn' : 4*(k+2)≤n)
    (hF : ∀ x∈F,x∈degreeFaces G (Finset.univ : Finset Vₙ) (k+2)) (hI : Intersecting F)
    (a : Vₙ → ℚ) (a' : Vₙ → Lₙ) (hn : 2*k+2 ≤ n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈(Finset.univ : Finset Vₙ).erase v)
    (hJ : (Finset.univ : Finset Vₙ).erase v \ l.toFinset=outsideClosed G (Finset.univ : Finset Vₙ) v)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G (Finset.univ : Finset Vₙ) v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).HasDepth (2*k+2))
    (hexJ : ∀ i ≤ k, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) i) (degreeSpace G (outsideClosed G (Finset.univ : Finset Vₙ) v) (i+1)))
    (hexH : ∀ i ≤ k+1, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G ((Finset.univ : Finset Vₙ).erase v) i) (degreeSpace G ((Finset.univ : Finset Vₙ).erase v) (i+1)))
    (hexD : ∀ i ≤ k+1, ExactAt (contraction a') (degreeSpace G (Finset.univ : Finset Vₙ) i) (degreeSpace G (Finset.univ : Finset Vₙ) (i+1)))
    (hlarge : numeratorAtomicMass (ratSeries (imageSeries G (Finset.univ : Finset Vₙ) a')) (k+1) (k+1) (2/3)+smallNearError k <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
      (Module.finrank ℚ (transitionW F v a) : ℚ)  ≤ 
        (forestPostorderNumerators G ((Finset.univ : Finset Vₙ).erase v) (outsideClosed G (Finset.univ : Finset Vₙ) v) l).D k (1/3)+smallNearError k := by
  rw [← forest_postorder_large_threshold hv a a' k hexJ (fun i hi => hexH i (by omega)) hexD] at hlarge
  obtain ⟨hX,_,_,hV⟩ := transition_space_memberships hF v a
  have Hsub : outsideClosed G (Finset.univ : Finset Vₙ) v⊆(Finset.univ : Finset Vₙ).erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  have HV : transitionV F v a ≤ (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).rational.piece (k+1) :=
    hV.trans (inf_le_inf (degreeSpace_mono G Hsub (k+1)) le_rfl)
  have HX : transitionX F v a ≤ (ExteriorAmbient.forestKernel G ((Finset.univ : Finset Vₙ).erase v) a).rational.piece (k+1) :=
    hX.trans (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz) (contraction_sq_eq_zero a))
  have H := tree_small_postorder_delete_coefficients hG hk hn' v a hexH
  let J := if k=2 then 2 else 3
  have E := exterior_tree_transition_small_large_cut_of_weights hk hF hI v a hn' _ hD
    (ExteriorAmbient.forestKernel_hasEmpty G _ a) (sup_le HX HV) hA hD
    (J:=J) (by dsimp [J]; split <;> omega) (by dsimp [J]; split <;> omega) H.1 H.2 hlarge
  rw [ExteriorAmbient.forestKernel_atomic_numerator,
    forestPostorderNumerators_D l hl hH hJ _ k hexH (Or.inr rfl)] at E
  exact E

#print axioms forestCentralNumerators_small_tail
#print axioms forest_postorder_small_tail

end HTTrees.Exterior
