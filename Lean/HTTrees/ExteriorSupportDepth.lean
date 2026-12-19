module

public import HTTrees.ExteriorInsideQuotient
public import HTTrees.GenericForestFacets
public import HTTrees.ContractionRelativeDepth

@[expose] public section

namespace HTTrees.Exterior

open ExactCover Cardinal

universe u

variable {F L V : Type u} [Field F] [Field L] [CharZero L] [Algebra F L] [LinearOrder V]

noncomputable def covectorInside (C : Finset V) (b : V → L) : V → L :=
  fun x => if x∈C then b x else 0

noncomputable def covectorOutside (C : Finset V) (b : V → L) : V → L :=
  fun x => if x∈C then 0 else b x

theorem covectorOutside_add_inside (C : Finset V) (b : V → L) :
    covectorOutside C b+covectorInside C b=b := by
  ext x
  by_cases hx : x∈C <;> simp [hx,covectorInside,covectorOutside]

private theorem zeroVertices_add_outside_subset {A D C : Finset V} (hDA : D⊆A)
    {a b : V → L} (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0) :
    zeroVertices (a+covectorOutside C b) D ⊆ zeroVertices b A := by
  intro x hx
  obtain ⟨hxD,hx0⟩ := mem_zeroVertices.mp hx
  have hxC : x∉C := by
    intro hxC
    exact hn x (Finset.mem_inter.mpr ⟨hxD,hxC⟩) (by simpa [covectorOutside,hxC] using hx0)
  exact mem_zeroVertices.mpr ⟨hDA hxD,by simpa [covectorOutside,hxC,ha x hxC] using hx0⟩

theorem forest_depth_on_enlargement {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D A : Finset V} (hDA : D⊆A) {d : ℕ} (hm : MinRankOn G D d) :
    (forestGradedSystem (L:=L) G D).HasDepth F A d := by
  intro b j hj ht x hx
  obtain ⟨hxD,hxc⟩ := mem_cycleSpace.mp hx
  have H := ht.trans_le (covector_trdeg_le (F:=F) b A)
  have Hn : A.card-d+j < A.card-(zeroVertices b A).card := by exact_mod_cast H
  have HE := Finset.card_le_card (zeroVertices_mono b hDA)
  exact forest_exact_lt_add_zeros hG b D hm (by omega) hxD hxc

/-- Supported forest contractions have the manuscript's depth loss bound,
provided all nonzero inside homology has a common inside degree. A direct
zero-coordinate count proves total exactness; rescaling the inside entries
is unnecessary. -/
theorem forest_support_kernel_image_depth [IsAlgClosed L] [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D A C : Finset V} (hDA : D⊆A)
    {d : ℕ} (hd : d≤A.card) (hm : MinRankOn G D d)
    (a : V → F) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0)
    {h : ℕ}
    (hH : ∀ i≠h, ∀ B⊆D \ C, Independent G B →
      ¬ HasDegreeHomology G (maskedDomain G D C B) (fun x => algebraMap F L (a x)) i) :
    ((forestGradedSystem (L:=L) G D).kernel (fun x => algebraMap F L (a x))).HasDepth F A (d-1) ∧
    ((forestGradedSystem (L:=L) G D).image (fun x => algebraMap F L (a x))).HasDepth F A (d-1) := by
  classical
  let S := forestGradedSystem (L:=L) G D
  let a' : V → L := fun x => algebraMap F L (a x)
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  have ha' (x : V) (hx : x∉C) : a' x=0 := by simp [a',ha x hx]
  have hn' (x : V) (hx : x∈D∩C) : a' x≠0 := by simpa [a'] using hn x hx
  refine S.kernel_image_depth_of_relative A hd (forest_depth_on_enlargement hG hDA hm) a ?_
  intro b j hj ht
  let bₒ := covectorOutside C b
  let bᵢ := covectorInside C b
  have Hₒ (x : V) (hx : x∈C) : bₒ x=0 := by simp [bₒ,covectorOutside,hx]
  have Hᵢ (x : V) (hx : x∉C) : bᵢ x=0 := by simp [bᵢ,covectorInside,hx]
  have hb : contraction bₒ+contraction bᵢ=contraction b := by
    rw [← show contraction (bₒ+bᵢ)=contraction bₒ+contraction bᵢ from
      map_add (contractionLinear (K:=L) (V:=V)) bₒ bᵢ,covectorOutside_add_inside]
  have Hnr : A.card-(d-1)+j < A.card-(zeroVertices b A).card := by
    exact_mod_cast ht.trans_le (covector_trdeg_le (F:=F) b A)
  have Hzero := Finset.card_le_card (zeroVertices_add_outside_subset hDA (b:=b) ha' hn')
  change (zeroVertices (a'+bₒ) D).card ≤ (zeroVertices b A).card at Hzero
  have HZA : (zeroVertices b A).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have HT (k : ℕ) (hk : k≤j+1) : ExactAt (contraction a'+contraction bₒ)
      (degreeSpace G D k) (degreeSpace G D (k+1)) := by
    intro x hx
    obtain ⟨hxD,hxc⟩ := mem_cycleSpace.mp hx
    have H := map_add (contractionLinear (K:=L) (V:=V)) a' bₒ
    have E : contraction (a'+bₒ) = contraction a'+contraction bₒ := H
    rw [← E] at hxc ⊢
    exact forest_exact_lt_add_zeros hG (a'+bₒ) D hm (by omega) hxD hxc
  have Q (k : ℕ) (hk : k≤j+1) :=
    exterior_full_quotient_exact_of_total G D C a' bₒ bᵢ ha' Hₒ Hᵢ k hH (HT k hk)
  simp only [hb] at Q
  exact ⟨FirstImage (contraction a') (degreeSpace G D j),Q j (by omega),Q (j+1) le_rfl⟩

/-- The depth loss holds for both phases of the manuscript order: initial
independent support and all later postorder supports. -/
theorem forest_ordered_support_kernel_image_depth [IsAlgClosed L] [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {D A C : Finset V} (hDA : D⊆A)
    {d : ℕ} (hd : d≤A.card) (hm : MinRankOn G D d)
    (a : V → F) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0)
    (horder : Independent G C ∨ ∃ (r : V) (S : Finset V), Independent G S ∧ S⊆C ∧
      ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C) :
    ((forestGradedSystem (L:=L) G D).kernel (fun x => algebraMap F L (a x))).HasDepth F A (d-1) ∧
    ((forestGradedSystem (L:=L) G D).image (fun x => algebraMap F L (a x))).HasDepth F A (d-1) := by
  let a' : V → L := fun x => algebraMap F L (a x)
  have hn' (x : V) (hx : x∈D∩C) : a' x≠0 := by simpa [a'] using hn x hx
  rcases horder with hC | ⟨r,S,hS,hSC,hpost⟩
  · exact forest_support_kernel_image_depth hG.isAcyclic hDA hd hm a ha hn
      (h:=0) (fun i hi B _ _ H => hi (independent_support_homology_degree_zero hC hn' H))
  · by_cases E : ∃ (i : ℕ) (B : Finset V), B⊆D \ C ∧ Independent G B ∧
      HasDegreeHomology G (maskedDomain G D C B) a' i
    · obtain ⟨h,B,hB,hBI,hBz⟩ := E
      exact forest_support_kernel_image_depth hG.isAcyclic hDA hd hm a ha hn (h:=h)
        (fun i hi X hX _ H =>
          hi (postorder_masks_same_homology_degree hG r hS hSC hpost hX hB hn' H hBz))
    · exact forest_support_kernel_image_depth hG.isAcyclic hDA hd hm a ha hn (h:=0)
        (fun i _ B hB hBI H => E ⟨i,B,hB,hBI,H⟩)

#print axioms forest_support_kernel_image_depth
#print axioms forest_ordered_support_kernel_image_depth

end HTTrees.Exterior
