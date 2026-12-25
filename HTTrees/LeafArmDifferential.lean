module

public import HTTrees.LeafArmReduction
public import HTTrees.ForestIsolatedEdge

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- The extra direct leaf at x realizes the stronger comparison in
the manuscript: the residual graph plus one isolated point embeds. -/
theorem leafArm_strong_comparison {G : SimpleGraph V} (hcomp : ForestCoefficientComparison G)
    {D : Finset V} {u v x a b : V} (h : LeafArm G D u v x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ (D.erase v).erase u) (hb : b ∈ (D.erase v).erase u)
    (hae : G.Adj a x) (hbe : G.Adj b x) (hab : a ≠ b)
    (hau : ∀ y ∈ (D.erase v).erase u, G.Adj a y → y = x)
    (hbu : ∀ y ∈ (D.erase v).erase u, G.Adj b y → y = x) :
    let J := (D.erase v).erase u
    CoeffNN (forestH G (J.erase x) (m-1) - forestH G (outsideClosed G J x) ((m-1)-1)*geom 1) := by
  let J := (D.erase v).erase u
  let K := J.erase x
  let R := outsideClosed G J x
  have hx : x ∈ J := LeafArm.parent_mem_J h
  have hJ : IsAdmissible G J (m-1) :=
    hm.erase_leaf_neighbor h.mem_leaf h.leaf_adj h.leaf_only
  have hK : IsAdmissible G K (m-1) := hJ.erase_support ha hae hau
  have hK' : IsAdmissible G (K.erase a) ((m-1)-1) := hK.erase a
  have hR : IsAdmissible G R ((m-1)-1) := hJ.outsideClosed hx
  have haK : a ∈ K := Finset.mem_erase.mpr ⟨hae.ne,ha⟩
  have hbR : b ∉ R := fun hb' => (mem_outsideClosed.mp hb').2.2 hbe.symm
  have hbi (y : V) (hy : y ∈ R) : ¬ G.Adj b y := by
    intro hyb
    have H := mem_outsideClosed.mp hy
    exact H.2.1 (hbu y H.1 hyb)
  have hai (y : V) (hy : y ∈ K) : ¬ G.Adj a y := by
    intro hya
    have H := Finset.mem_erase.mp hy
    exact H.1 (hau y H.2 hya)
  have hsubset : insert b R ⊆ K.erase a := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_erase.mpr ⟨hbe.ne,hb⟩⟩,?_⟩
    intro y hy
    obtain ⟨hyJ,hyx,hya⟩ := mem_outsideClosed.mp hy
    exact Finset.mem_erase.mpr ⟨fun e => hya (e.symm ▸ hae.symm),Finset.mem_erase.mpr ⟨hyx,hyJ⟩⟩
  have hB := (hR.add_isolate hbR hbi).lower
  rw [Int.add_sub_cancel] at hB
  have H := hcomp (insert b R) (K.erase a) ((m-1)-1) hsubset hB hK'
  have H₁ : forestH G (insert b R) ((m-1)-1) = forestH G R ((m-1)-1) * geom 1 := by
    rw [forestH_isolated G _ (Finset.mem_insert_self _ _)
      (fun y hy => (Finset.mem_insert.mp hy).elim (fun e => e.symm ▸ (fun ha : G.Adj b b => ha.ne rfl)) (hbi y)),
      Finset.erase_insert hbR,forestH_lower]
  rw [H₁,← forestH_isolated G _ haK hai] at H
  exact H

/-- Local forest induction at a pendant path, with either of the two
coefficient-comparison premises from the argument. -/
theorem leafArm_differential_of_comparison {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {u v x a : V} (h : LeafArm G D u v x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ (D.erase v).erase u) (hae : G.Adj a x)
    (hau : ∀ y ∈ (D.erase v).erase u, G.Adj a y → y = x)
    (hcomp : let J := (D.erase v).erase u
      let Q := forestH G (J.erase x) (m-1)
      let R := forestH G (outsideClosed G J x) ((m-1)-1)
      CoeffNN (Q-R*geom 1) ∨ CoeffNN (Q-(1+X)*R))
    (ih : ∀ A ⊆ D, A.card < D.card → ∀ k : ℤ, IsAdmissible G A k →
      SmoothNN (differentialE ((A.card : ℚ)-k) (forestH G A k))) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) := by
  let J := (D.erase v).erase u
  let K := J.erase x
  let R := outsideClosed G J x
  have hx : x ∈ J := LeafArm.parent_mem_J h
  have hJ : IsAdmissible G J (m-1) := hm.erase_leaf_neighbor h.mem_leaf h.leaf_adj h.leaf_only
  have hK : IsAdmissible G K (m-1) := hJ.erase_support ha hae hau
  have hR : IsAdmissible G R ((m-1)-1) := hJ.outsideClosed hx
  have hsubset : J ⊆ D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hcJ : J.card + 2 = D.card := by
    have hv := Finset.card_erase_add_one h.mem_centre
    have hu := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨h.leaf_adj.ne,h.mem_leaf⟩)
    change ((D.erase v).erase u).card + 2 = D.card
    omega
  have hcK : K.card + 3 = D.card := by
    have H := Finset.card_erase_add_one hx
    change (J.erase x).card + 3 = D.card
    omega
  have h₁ := ih J hsubset (by omega : J.card < D.card) (m-1) hJ
  have h₂ := ih K ((Finset.erase_subset _ _).trans hsubset) (by omega : K.card < D.card) (m-1) hK
  obtain ⟨H₁,H₂⟩ := leafArm_series_decompositions h m
  rw [H₁]
  apply local_single_leaf _ _ _ _ H₂ _ _ (coeffNN_forestH hG hK) (coeffNN_forestH hG hR)
    hcomp
  · have H : (J.card : ℚ) + 2 = D.card := by exact_mod_cast hcJ
    have He : (J.card : ℚ)-((m-1 : ℤ) : ℚ) = (D.card : ℚ)-m-1 := by
      rw [Int.cast_sub,Int.cast_one]
      linarith
    rwa [He] at h₁
  · have H : (K.card : ℚ) + 3 = D.card := by exact_mod_cast hcK
    have He : (K.card : ℚ)-((m-1 : ℤ) : ℚ) = (D.card : ℚ)-m-2 := by
      rw [Int.cast_sub,Int.cast_one]
      linarith
    rwa [He] at h₂

/-- Conditional forest induction branch for a pendant path at an x
with two direct leaves. Only the general coefficient comparison is
imported as a premise, not the desired differential inequality. -/
theorem leafArm_differential_of_two_parent_leaves {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hcomp : ForestCoefficientComparison G)
    {D : Finset V} {u v x a b : V} (h : LeafArm G D u v x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ (D.erase v).erase u) (hb : b ∈ (D.erase v).erase u)
    (hae : G.Adj a x) (hbe : G.Adj b x) (hab : a ≠ b)
    (hau : ∀ y ∈ (D.erase v).erase u, G.Adj a y → y = x)
    (hbu : ∀ y ∈ (D.erase v).erase u, G.Adj b y → y = x)
    (ih : ∀ A ⊆ D, A.card < D.card → ∀ k : ℤ, IsAdmissible G A k →
      SmoothNN (differentialE ((A.card : ℚ)-k) (forestH G A k))) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) :=
  leafArm_differential_of_comparison hG h hm ha hae hau
    (Or.inl (leafArm_strong_comparison hcomp h hm ha hb hae hbe hab hau hbu)) ih

/-- The weaker local comparison uses a second pendant arm: in the
residual domain its leaf is isolated, and restoring its center gives
exactly a factor 1+X. -/
theorem leafArm_weak_comparison {G : SimpleGraph V} (hcomp : ForestCoefficientComparison G)
    {D : Finset V} {u v x a b c : V} (h : LeafArm G D u v x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ (D.erase v).erase u) (hae : G.Adj a x)
    (hau : ∀ y ∈ (D.erase v).erase u, G.Adj a y → y = x)
    (hbc : LeafArm G ((D.erase v).erase u) b c x) (hca : c ≠ a)
    (hbx : ¬ G.Adj x b) :
    let J := (D.erase v).erase u
    CoeffNN (forestH G (J.erase x) (m-1) - (1+X)*forestH G (outsideClosed G J x) ((m-1)-1)) := by
  let J := (D.erase v).erase u
  let K := J.erase x
  let R := outsideClosed G J x
  have hx : x ∈ J := LeafArm.parent_mem_J h
  have hJ : IsAdmissible G J (m-1) :=
    hm.erase_leaf_neighbor h.mem_leaf h.leaf_adj h.leaf_only
  have hK : IsAdmissible G K (m-1) := hJ.erase_support ha hae hau
  have hK' : IsAdmissible G (K.erase a) ((m-1)-1) := hK.erase a
  have hR : IsAdmissible G R ((m-1)-1) := hJ.outsideClosed hx
  have haK : a ∈ K := Finset.mem_erase.mpr ⟨hae.ne,ha⟩
  have hbR : b ∈ R := mem_outsideClosed.mpr ⟨hbc.mem_leaf,hbc.parent_ne_leaf.symm,hbx⟩
  have hcR : c ∉ R := fun hc' => (mem_outsideClosed.mp hc').2.2 hbc.centre_adj.symm
  have hbi (y : V) (hy : y ∈ R) : ¬ G.Adj b y := by
    intro hyb
    have H := hbc.leaf_only y (mem_outsideClosed.mp hy).1 hyb
    exact hcR (H ▸ hy)
  have hci (y : V) (hy : y ∈ R) (hcy : G.Adj c y) : y = b :=
    (hbc.centre_only y (mem_outsideClosed.mp hy).1 hcy).resolve_right (mem_outsideClosed.mp hy).2.1
  have hai (y : V) (hy : y ∈ K) : ¬ G.Adj a y := by
    intro hya
    have H := Finset.mem_erase.mp hy
    exact H.1 (hau y H.2 hya)
  have hsubset : insert c R ⊆ K.erase a := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hca,Finset.mem_erase.mpr ⟨hbc.centre_adj.ne,hbc.mem_centre⟩⟩,?_⟩
    intro y hy
    obtain ⟨hyJ,hyx,hya⟩ := mem_outsideClosed.mp hy
    exact Finset.mem_erase.mpr ⟨fun e => hya (e.symm ▸ hae.symm),Finset.mem_erase.mpr ⟨hyx,hyJ⟩⟩
  have hB := IsAdmissible.insert_on_isolate hbR hcR hbc.leaf_adj hbi hci hR
  have H := hcomp (insert c R) (K.erase a) ((m-1)-1) hsubset hB hK'
  rw [forestH_insert_on_isolate hbR hcR hbc.leaf_adj hbi hci,← forestH_isolated G _ haK hai] at H
  exact H

theorem leafArm_differential_of_other_arm {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hcomp : ForestCoefficientComparison G)
    {D : Finset V} {u v x a b c : V} (h : LeafArm G D u v x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ (D.erase v).erase u) (hae : G.Adj a x)
    (hau : ∀ y ∈ (D.erase v).erase u, G.Adj a y → y = x)
    (hbc : LeafArm G ((D.erase v).erase u) b c x) (hca : c ≠ a)
    (hbx : ¬ G.Adj x b)
    (ih : ∀ A ⊆ D, A.card < D.card → ∀ k : ℤ, IsAdmissible G A k →
      SmoothNN (differentialE ((A.card : ℚ)-k) (forestH G A k))) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) :=
  leafArm_differential_of_comparison hG h hm ha hae hau
    (Or.inr (leafArm_weak_comparison hcomp h hm ha hae hau hbc hca hbx)) ih

#print axioms leafArm_differential_of_other_arm
#print axioms leafArm_weak_comparison
#print axioms leafArm_strong_comparison
#print axioms leafArm_differential_of_two_parent_leaves

end HTTrees.ForestAnalytic
