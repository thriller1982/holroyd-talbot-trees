module

public import HTTrees.ExteriorTransitionCuts
public import HTTrees.TransitionCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {n : ℕ}

local notation "Vₙ" => Fin n

theorem transition_sum_in_independent_ambient {G : SimpleGraph Vₙ} {D : Finset Vₙ} {F : Finset (Finset Vₙ)}
    {k : ℕ} (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (v : Vₙ) (a : Vₙ → ℚ) :
    transitionX F v a ⊔ transitionV F v a ≤
      ((ExteriorAmbient.forestImage G (D.erase v) a).sup
        (ExteriorAmbient.forestKernel G (outsideClosed G D v) a)).rational.piece (k+1) := by
  obtain ⟨hx,_,_,hv⟩ := transition_space_memberships hF v a
  exact sup_le_sup hx hv

theorem transition_sum_in_kernel {G : SimpleGraph Vₙ} {D : Finset Vₙ} {F : Finset (Finset Vₙ)}
    {k : ℕ} (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (v : Vₙ) (a : Vₙ → ℚ) :
    transitionX F v a ⊔ transitionV F v a ≤
      (ExteriorAmbient.forestKernel G (D.erase v) a).rational.piece (k+1) := by
  obtain ⟨hx,_,_,hv⟩ := transition_space_memberships hF v a
  have H : outsideClosed G D v⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  apply sup_le
  · exact hx.trans (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz)
      (contraction_sq_eq_zero a))
  · exact hv.trans (inf_le_inf (degreeSpace_mono G H _) le_rfl)

theorem transition_independent_ambient_depth {G : SimpleGraph Vₙ} {D : Finset Vₙ} {v : Vₙ}
    {a : Vₙ → ℚ} (ha : ∀ x∉outsideClosed G D v, a x=0) {d : ℕ} (hd : d≤n)
    (hH : (ExteriorAmbient.forestImage G (D.erase v) a).HasDepth d)
    (hJ : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth d)
    (hJ' : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth d) :
    ((ExteriorAmbient.forestImage G (D.erase v) a).sup
      (ExteriorAmbient.forestKernel G (outsideClosed G D v) a)).HasDepth d := by
  have H : outsideClosed G D v⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  exact covector_forestAmbientSum_depth H ha hd hH hJ
    ((ExteriorAmbient.forestImage G (outsideClosed G D v) a).depth_mono (Nat.sub_le ..) hJ')

/-- The actual T6 consequence in terms of normalized ambient measures.
The large case uses the image-plus-link-kernel ambient in the first
phase, or the deletion kernel ambient in the second phase. -/
theorem exterior_transition_large_cut {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n)
    (S : ExteriorAmbient n) (hS : S.HasDepth (2*k+2))
    (hSV : transitionX F v a ⊔ transitionV F v a ≤ S.rational.piece (k+1))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    {e : ℚ} (hSe : S.cutError (k+1) (k+1)≤e)
    (hDe : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+2) k≤e)
    (hlarge : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).cutMass k (k+2) (2/3) +
      S.cutMass (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
    (Module.finrank ℚ (transitionW F v a) : ℚ)≤
      (ExteriorAmbient.forestKernel G (D.erase v) a).cutMass (k+2) k (1/3)+e := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B := ExteriorAmbient.forestKernel G (D.erase v) a
  have m1 : k+1+(k+1)=2*k+2 := by omega
  have m2 : k+(k+2)=2*k+2 := by omega
  have m3 : k+2+k=2*k+2 := by omega
  have m4 : k+1+(k+2)-1=2*k+2 := by omega
  obtain ⟨_,hY,hW,_⟩ := transition_space_memberships hF v a
  obtain ⟨hYW,_,hSVW,_⟩ := transition_wedge_relations hF hI v a
  obtain ⟨z,_,hy,hw⟩ := A.cross_cut B hk (by omega : 0<k+2) (by omega)
    (m2.symm ▸ hA) (m2.symm ▸ hD) hY hW hYW
  obtain ⟨u,_,_,hx,hwu⟩ := S.near_cross_cut B (by omega : 0<k+1) (by omega : 0<k+2) (by omega)
    (m4.symm ▸ hS) (m4.symm ▸ hD) hSV hW hSVW
  rw [show k+2-1=k+1 by omega] at hx
  rw [show k+1-1=k by omega] at hwu
  have he := (S.cutError_nonneg (p:=k+1) (q:=k+1) (by omega) (m1.symm ▸ hS)).trans hSe
  exact transition_large_cut_comparison (A.cutMass k (k+2)) (B.cutMass (k+2) k)
    (S.cutMass (k+1) (k+1))
    (A.cutMass_mono (by omega) (m2.symm ▸ hA)) (B.cutMass_mono (by omega) (m3.symm ▸ hD))
    (S.cutMass_mono (by omega) (m1.symm ▸ hS)) he hy hw
    (hx.trans (add_le_add le_rfl hSe)) (hwu.trans (add_le_add le_rfl hDe)) hlarge

#print axioms transition_independent_ambient_depth
#print axioms exterior_transition_large_cut

end HTTrees.Exterior
