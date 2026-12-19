module

public import HTTrees.ExteriorTransitionSpaces
public import HTTrees.ExteriorAmbientCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem transition_H_J_depth {G : SimpleGraph Vₙ} (hG : G.IsTree) {D C : Finset Vₙ}
    {v : Vₙ} (hv : v∈D) (k : ℕ) (hm : MinRankOn G D (2*k+4))
    (a : Vₙ → ℚ) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (horder : Independent G C ∨ ∃ (r : Vₙ) (S : Finset Vₙ), Independent G S ∧ S⊆C ∧
      ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C) :
    let H := D.erase v
    let J := outsideClosed G D v
    2*k+2≤n ∧
    (ExteriorAmbient.forestKernel G H a).HasDepth (2*k+2) ∧
    (ExteriorAmbient.forestImage G H a).HasDepth (2*k+2) ∧
    (ExteriorAmbient.forestKernel G J a).HasDepth (2*k+2) ∧
    (ExteriorAmbient.forestImage G J a).HasDepth (2*k+2) := by
  obtain ⟨B,hB⟩ := exists_maximalIn G D
  have hc := (hm B hB).trans ((Finset.card_le_card hB.1).trans (Finset.card_le_univ D))
  rw [Fintype.card_fin] at hc
  have hH := covector_ordered_support_depth hG (hm.erase v) a ha
    (fun _ hx => han _ (Finset.mem_inter.mp hx).2) horder
  have hJ := covector_ordered_support_depth hG (hm.outsideClosed hv) a ha
    (fun _ hx => han _ (Finset.mem_inter.mp hx).2) horder
  refine ⟨by omega,?_,?_,?_,?_⟩
  · exact hH.1
  · exact hH.2
  · exact hJ.1
  · exact hJ.2

/-- The first T5 row, the X₀ versus V portion of the middle row, and all
three simultaneous bounds in its last row, using actual ambient cut masses. -/
theorem exterior_transition_basic_cuts {G : SimpleGraph Vₙ} {D : Finset Vₙ}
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
      (Module.finrank ℚ Y : ℚ)≤A.cutMass k (k+2) z ∧
      (Module.finrank ℚ W : ℚ)≤DD.cutMass (k+2) k (1-z)) ∧
    (∃ s, QuotaAdmissibleCut (k+1) (k+1) s ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.cutMass (k+1) (k+1) s ∧
      (Module.finrank ℚ V : ℚ)≤B.cutMass (k+1) (k+1) (1-s)) ∧
    (∃ u : ℚ, 0≤u ∧ u≤1 ∧
      (Module.finrank ℚ U : ℚ)≤B.cutMass (k+1) (k+1) u+e ∧
      (Module.finrank ℚ I : ℚ)≤A.cutMass (k+1) (k+1) (1-u) ∧
      (Module.finrank ℚ W : ℚ)≤DD.cutMass (k+2) k (1-u)+e) := by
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
  have m3 : k+2+k=2*k+2 := by omega
  have m4 : k+1+(k+2)-1=2*k+2 := by omega
  have hX₀A : X₀≤A.rational.piece (k+1) := transitionX₀_le_image hF v a hX₀
  have hX₀B : X₀≤B.rational.piece (k+1) := hX₀A.trans
    (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz) (contraction_sq_eq_zero a))
  have hUB : U≤B.rational.piece (k+1) := sup_le hX₀B hV
  have hIA : I≤A.rational.piece (k+1) := inf_le_left.trans hX₀A
  have hUW : WedgeZero U W := wedgeZero_mono hXW
    (sup_le_sup (inf_le_left : X₀≤transitionX F v a) le_rfl) le_rfl
  have zCuts := A.cross_cut DD hk (by omega : 0<k+2) mn
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  have sCuts := A.cross_cut B (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
    (m1.symm ▸ hA) (m1.symm ▸ hB) hX₀A hV (wedgeZero_mono hXV inf_le_left le_rfl)
  obtain ⟨u,hu,HU,HI⟩ := B.cross_cut A (by omega : 0<k+1) (by omega : 0<k+1) (by omega)
    (m1.symm ▸ hB) (m1.symm ▸ hA) hUB hIA hUI
  obtain ⟨v',hv'0,hv'1,HV,HW⟩ := B.near_cross_cut DD (by omega : 0<k+1) (by omega : 0<k+2)
    (by omega) (m4.symm ▸ hB) (m4.symm ▸ hD) hUB hW hUW
  rw [show k+2-1=k+1 by omega] at HV
  rw [show k+1-1=k by omega] at HW
  have hBE := B.cutError_nonneg (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hB)
  have he : 0≤e := hBE.trans (le_max_left _ _)
  have mA := A.cutMass_mono (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hA)
  have mDD := DD.cutMass_mono (p:=k+2) (q:=k) (by omega) (m3.symm ▸ hD)
  have hu0 : 0≤u := hu.bounds.1
  have hu1 : u≤1 := hu.bounds.2
  refine ⟨zCuts,sCuts,min u v',le_min hu0 hv'0,(min_le_left _ _).trans hu1,?_,?_,?_⟩
  · rcases le_total u v' with he' | he'
    · rw [min_eq_left he']
      linarith
    · rw [min_eq_right he']
      exact HV.trans (add_le_add le_rfl (le_max_left _ _))
  · exact HI.trans (mA (sub_le_sub_left (min_le_left _ _) _))
  · exact HW.trans (add_le_add (mDD (sub_le_sub_left (min_le_right _ _) _)) (le_max_right _ _))

#print axioms transition_H_J_depth
#print axioms exterior_transition_basic_cuts

end HTTrees.Exterior
