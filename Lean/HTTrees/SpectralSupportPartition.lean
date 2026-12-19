module

public import HTTrees.SpectralReverseMarked
public import HTTrees.TreeTerminalSupportBound

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic
open scoped BigOperators PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

/-- A collection of distinct supports, with one distinct private leaf for
each support and no leaf also a selected support. -/
structure SpectralSupportChoice (G : SimpleGraph V) where
  Y : Finset V
  leaf : V→V
  privateLeaf : ∀ v∈Y, LeafAt G (leaf v) v
  outside : ∀ v∈Y, leaf v∉Y

namespace SpectralSupportChoice
variable {G : SimpleGraph V} (S : SpectralSupportChoice G)

theorem leaf_inj : Set.InjOn S.leaf (↑S.Y : Set V) := by
  intro v hv w hw E
  exact ((S.privateLeaf v hv).2 w (E.symm ▸ (S.privateLeaf w hw).1)).symm

theorem leaf_disjoint : Disjoint S.Y (S.Y.image S.leaf) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact S.outside v hv hx

noncomputable def residual (E : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ (S.Y∪S.Y.image S.leaf)).filter (fun x=>∀ v∈E, ¬G.Adj v x)

def availableLeaves (E : Finset V) := (S.Y\E).image S.leaf

theorem residual_mono {E F : Finset V} (h : E⊆F) : S.residual F⊆S.residual E := by
  classical
  intro x hx
  obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hb,fun v hv=>ha v (h hv)⟩

theorem availableLeaves_sub (E : Finset V) : S.availableLeaves E⊆S.Y.image S.leaf :=
  Finset.image_subset_image Finset.sdiff_subset

theorem residual_disjoint_supports (E : Finset V) : Disjoint (S.residual E) S.Y := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_union_left _ hy)

theorem residual_disjoint_leaves (E : Finset V) : Disjoint (S.residual E) (S.Y.image S.leaf) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_union_right _ hy)

theorem residual_card_bound (E : Finset V) :
    (S.residual E).card+2*S.Y.card ≤ Fintype.card V := by
  classical
  have Sub : S.residual E⊆Finset.univ \ (S.Y∪S.Y.image S.leaf) := by
    unfold residual
    exact Finset.filter_subset _ _
  have H := Finset.card_le_card Sub
  have C := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S.Y∪S.Y.image S.leaf))
  rw [Finset.card_union_of_disjoint S.leaf_disjoint,Finset.card_image_of_injOn S.leaf_inj,
    Finset.card_univ] at C
  omega

theorem availableLeaves_card {E : Finset V} (hE : E⊆S.Y) :
    (S.availableLeaves E).card+E.card=S.Y.card := by
  rw [availableLeaves,Finset.card_image_of_injOn (S.leaf_inj.mono Finset.sdiff_subset),
    Finset.card_sdiff_add_card_eq_card hE]

theorem leaf_adj_owner {v x : V} (hv : v∈S.Y) (h : G.Adj (S.leaf v) x) :
    x=v := (S.privateLeaf v hv).2 x h

theorem partition_union_independent {E A L : Finset V}
    (hE : E∈independentFaces G S.Y) (hA : A∈independentFaces G (S.residual E))
    (hL : L⊆S.availableLeaves E) : Independent G (E∪A∪L) := by
  classical
  obtain ⟨hEY,hEI⟩ := mem_independentFaces.mp hE
  obtain ⟨hAR,hAI⟩ := mem_independentFaces.mp hA
  intro x hx y hy hne hxy
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hEI hx hy hne hxy
    · exact (Finset.mem_filter.mp (hAR hy)).2 x hx hxy
    · exact (Finset.mem_filter.mp (hAR hx)).2 y hy hxy.symm
    · exact hAI hx hy hne hxy
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hL hy)
    have V := Finset.mem_sdiff.mp hv
    have eq := S.leaf_adj_owner V.1 hxy.symm
    rcases Finset.mem_union.mp hx with hx|hx
    · exact V.2 (eq ▸ hx)
    · exact Finset.disjoint_left.mp (S.residual_disjoint_supports E) (hAR hx) (eq.symm ▸ V.1)
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hL hx)
    have V := Finset.mem_sdiff.mp hv
    have eq := S.leaf_adj_owner V.1 hxy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact V.2 (eq ▸ hy)
    · exact Finset.disjoint_left.mp (S.residual_disjoint_supports E) (hAR hy) (eq.symm ▸ V.1)
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hL hx)
    have V := Finset.mem_sdiff.mp hv
    obtain ⟨w,hw,ew⟩ := Finset.mem_image.mp (hL hy)
    have eq := S.leaf_adj_owner V.1 hxy
    exact S.outside w (Finset.mem_sdiff.mp hw).1 ((ew.trans eq).symm ▸ V.1)

theorem residual_minRank {K : ℕ} (hm : MinRankOn G Finset.univ K) {E : Finset V}
    (hE : E∈independentFaces G S.Y) : MinRankOn G (S.residual E) (K-S.Y.card) := by
  classical
  intro A hA
  obtain ⟨hEY,_⟩ := mem_independentFaces.mp hE
  let L := S.availableLeaves E
  let C := E∪A∪L
  have hI : Independent G C := S.partition_union_independent hE
    (mem_independentFaces.mpr ⟨hA.1,hA.2.1⟩) (by exact le_rfl)
  have hC : MaximalIn G Finset.univ C := by
    refine ⟨Finset.subset_univ _,hI,?_⟩
    intro x _ hx
    by_cases hxy : x∈S.Y
    · have hnx : x∉E := fun h=>hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      exact ⟨S.leaf x,Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x,Finset.mem_sdiff.mpr ⟨hxy,hnx⟩,rfl⟩),(S.privateLeaf x hxy).1.symm⟩
    · by_cases hxl : x∈S.Y.image S.leaf
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hxl
        have hY : y∈E := by
          by_contra hyE
          exact hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_sdiff.mpr ⟨hy,hyE⟩,rfl⟩))
        exact ⟨y,Finset.mem_union_left _ (Finset.mem_union_left _ hY),(S.privateLeaf y hy).1⟩
      · by_cases hN : ∀ v∈E,¬G.Adj v x
        · have hxR : x∈S.residual E := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>(Finset.mem_union.mp h).elim hxy hxl⟩,hN⟩
          obtain ⟨v,hv,ha⟩ := hA.2.2 x hxR (fun h=>hx (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          exact ⟨v,Finset.mem_union_left _ (Finset.mem_union_right _ hv),ha⟩
        · push Not at hN
          obtain ⟨v,hv,ha⟩ := hN
          exact ⟨v,Finset.mem_union_left _ (Finset.mem_union_left _ hv),ha.symm⟩
  have DA : Disjoint E A := (S.residual_disjoint_supports E).symm.mono hEY hA.1
  have DL : Disjoint (E∪A) L :=
    Finset.disjoint_union_left.mpr ⟨S.leaf_disjoint.mono hEY (S.availableLeaves_sub E),
      (S.residual_disjoint_leaves E).mono hA.1 (S.availableLeaves_sub E)⟩
  have hcard : C.card=A.card+S.Y.card := by
    dsimp [C,L]
    rw [Finset.card_union_of_disjoint DL,Finset.card_union_of_disjoint DA]
    have Ecard : L.card+E.card=S.Y.card := S.availableLeaves_card hEY
    change E.card+A.card+L.card=A.card+S.Y.card
    omega
  have H := hm C hC
  omega

#print axioms SpectralSupportChoice.residual_minRank
end SpectralSupportChoice
end HTTrees.Exterior
