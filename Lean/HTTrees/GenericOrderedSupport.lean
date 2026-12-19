module

public import HTTrees.ExteriorSupportDepth
public import HTTrees.GenericDepthFacet

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)
local notation "Fₙ" => covectorGround (Fin n) 0

noncomputable def covectorForestKernel (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ) :=
  (forestGradedSystem G D).kernel (fun x => algebraMap ℚ Lₙ (a x))

noncomputable def covectorForestImage (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ) :=
  (forestGradedSystem G D).image (fun x => algebraMap ℚ Lₙ (a x))

theorem covector_ordered_support_depth {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {D C : Finset Vₙ} {d : ℕ} (hm : MinRankOn G D d)
    (a : Vₙ → ℚ) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0)
    (horder : Independent G C ∨ ∃ (r : Vₙ) (S : Finset Vₙ), Independent G S ∧ S⊆C ∧
      ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C) :
    (covectorForestKernel G D a).HasDepth Fₙ Finset.univ (d-1) ∧
    (covectorForestImage G D a).HasDepth Fₙ Finset.univ (d-1) := by
  let a' : Vₙ → Fₙ := fun x => algebraMap ℚ Fₙ (a x)
  have ha' (x : Vₙ) (hx : x∉C) : a' x=0 := by simp [a',ha x hx]
  have hn' (x : Vₙ) (hx : x∈D∩C) : a' x≠0 := by simpa [a'] using hn x hx
  have E (x : Vₙ) : algebraMap Fₙ Lₙ (a' x)=algebraMap ℚ Lₙ (a x) :=
    IsScalarTower.algebraMap_apply ℚ Fₙ Lₙ (a x) |>.symm
  have hd : d≤(Finset.univ : Finset Vₙ).card := by
    obtain ⟨B,hB⟩ := exists_maximalIn G D
    exact (hm B hB).trans ((Finset.card_le_card hB.1).trans (Finset.card_le_univ D))
  simpa only [E,covectorForestKernel,covectorForestImage] using
    forest_ordered_support_kernel_image_depth hG (Finset.subset_univ D) hd hm a' ha' hn' horder
      (L:=Lₙ)

theorem covector_forestKernel_pivot_extend {G : SimpleGraph Vₙ} {D : Finset Vₙ} {a : Vₙ → ℚ} {d : ℕ}
    (hd : d≤n) (H : (covectorForestKernel G D a).HasDepth Fₙ Finset.univ d)
    {s : Finset Vₙ} (hs : s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestKernel G D a) 0))
    (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestKernel G D a) 0) := by
  apply covector_depth_pivot_extend (covectorForestKernel G D a) (fun _ => rfl) ?_ hd H hs hr
  intro k x hx
  exact projectDegree_eq_self G D k (mem_cycleSpace.mp hx).1

theorem covector_forestImage_pivot_extend {G : SimpleGraph Vₙ} {D : Finset Vₙ} {a : Vₙ → ℚ} {d : ℕ}
    (hd : d≤n) (H : (covectorForestImage G D a).HasDepth Fₙ Finset.univ d)
    {s : Finset Vₙ} (hs : s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestImage G D a) 0))
    (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestImage G D a) 0) := by
  apply covector_depth_pivot_extend (covectorForestImage G D a) (fun _ => rfl) ?_ hd H hs hr
  intro k x hx
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  exact projectDegree_eq_self G D k (contraction_mem_degreeSpace G D _ _ hu)

#print axioms covector_ordered_support_depth
#print axioms covector_forestKernel_pivot_extend
#print axioms covector_forestImage_pivot_extend

end HTTrees.Exterior
