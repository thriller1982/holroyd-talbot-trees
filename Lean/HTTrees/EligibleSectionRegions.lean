module

public import HTTrees.EligibleShadowInduction
public import HTTrees.ShadowSectionCompression

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α : Type*} [LinearOrder α]

theorem blockInitial_erase {D B : Finset α} (h : BlockInitial D B) (a : α) :
    BlockInitial (D.erase a) (B.erase a) := by
  refine ⟨Finset.erase_subset_erase a h.1,?_⟩
  intro x hx y hy hyx
  exact mem_erase.mpr ⟨(mem_erase.mp hy).1,h.2 _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy) hyx⟩

theorem eligibleSections_away_subset {D B : Finset α} {F : Finset (Finset α)} {s : ℕ} (a : α)
    (hF : F⊆eligibleSets D B s) : shadowSectionAway F a⊆eligibleSets (D.erase a) (B.erase a) s := by
  intro x hx
  obtain ⟨hx,ha⟩ := mem_shadowSectionAway.mp hx
  obtain ⟨hP,hB⟩ := mem_filter.mp (hF hx)
  obtain ⟨hD,hk⟩ := mem_powersetCard.mp hP
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hk⟩,?_⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun e => ha (e ▸ hy),hD hy⟩
  · obtain ⟨y,hy⟩ := hB
    obtain ⟨hyx,hyB⟩ := mem_inter.mp hy
    exact ⟨y,mem_inter.mpr ⟨hyx,mem_erase.mpr ⟨fun e => ha (e ▸ hyx),hyB⟩⟩⟩

theorem eligibleSections_at_subset {D B : Finset α} {F : Finset (Finset α)} {s : ℕ} (a : α)
    (hF : F⊆eligibleSets D B (s+1)) : shadowSectionAt F a⊆(D.erase a).powersetCard s := by
  intro x hx
  obtain ⟨ha,hx⟩ := mem_shadowSectionAt.mp hx
  obtain ⟨hD,hc⟩ := mem_powersetCard.mp (mem_filter.mp (hF hx)).1
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro y hy
    exact mem_erase.mpr ⟨fun e => ha (e ▸ hy),hD (mem_insert_of_mem hy)⟩
  · rw [card_insert_of_notMem ha] at hc
    omega

theorem eligibleSections_at_eligible_subset {D B : Finset α} {F : Finset (Finset α)} {s : ℕ}
    {a : α} (ha : a∉B) (hF : F⊆eligibleSets D B (s+1)) :
    shadowSectionAt F a⊆eligibleSets (D.erase a) (B.erase a) s := by
  intro x hx
  have H := eligibleSections_at_subset a hF hx
  obtain ⟨_,K⟩ := mem_shadowSectionAt.mp hx
  obtain ⟨y,hy⟩ := (mem_filter.mp (hF K)).2
  obtain ⟨hY,hyB⟩ := mem_inter.mp hy
  have yne : y≠a := fun e => ha (e ▸ hyB)
  exact mem_filter.mpr ⟨H,⟨y,mem_inter.mpr ⟨mem_of_mem_insert_of_ne hY yne,mem_erase.mpr ⟨yne,hyB⟩⟩⟩⟩

theorem eligibleSections_combine_subset {D B : Finset α} {U V : Finset (Finset α)} {s : ℕ}
    {a : α} (ha : a∈D) (hU : U⊆eligibleSets (D.erase a) (B.erase a) (s+1))
    (hV : V⊆(D.erase a).powersetCard s)
    (hB : a∈B ∨ V⊆eligibleSets (D.erase a) (B.erase a) s) :
    combineShadowSections U V a⊆eligibleSets D B (s+1) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨T,⟨y,hy⟩⟩ := mem_filter.mp (hU hx)
    obtain ⟨hD,hk⟩ := mem_powersetCard.mp T
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hD.trans (erase_subset _ _),hk⟩,
      ⟨y,mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_of_mem_erase (mem_inter.mp hy).2⟩⟩⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hD,hk⟩ := mem_powersetCard.mp (hV hy)
    have hna : a∉y := fun e => notMem_erase _ _ (hD e)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha,hD.trans (erase_subset _ _)⟩,
      (card_insert_of_notMem hna).trans (congrArg (·+1) hk)⟩,?_⟩
    rcases hB with hB|hB
    · exact ⟨a,mem_inter.mpr ⟨mem_insert_self _ _,hB⟩⟩
    · obtain ⟨v,hv⟩ := (mem_filter.mp (hB hy)).2
      obtain ⟨vY,vB⟩ := mem_inter.mp hv
      exact ⟨v,mem_inter.mpr ⟨mem_insert_of_mem vY,mem_of_mem_erase vB⟩⟩

theorem colex_insert_both_lt_iff {a : α} {x y : Finset α} (hx : a∉x) (hy : a∉y) :
    toColex (insert a x)<toColex (insert a y) ↔ toColex x<toColex y := by
  simp only [toColex_lt_toColex_iff_exists_forall_lt, mem_insert]
  constructor
  · rintro ⟨z,hz,hzy,hall⟩
    have za : z≠a := fun e => hzy (Or.inl e)
    exact ⟨z,hz.resolve_left za,fun e => hzy (Or.inr e),fun w hw hwy =>
      hall w (Or.inr hw) (fun e => e.elim (fun e => hx (e ▸ hw)) hwy)⟩
  · rintro ⟨z,hz,hzy,hall⟩
    exact ⟨z,Or.inr hz,fun e => e.elim (fun e => hy (e ▸ hz)) hzy,
      fun w hw hwy => hall w (hw.resolve_left (fun e => hwy (Or.inl e))) (fun e => hwy (Or.inr e))⟩

theorem colex_insert_both_le_iff {a : α} {x y : Finset α} (hx : a∉x) (hy : a∉y) :
    toColex (insert a x)≤toColex (insert a y) ↔ toColex x≤toColex y := by
  simpa only [not_lt] using not_congr (colex_insert_both_lt_iff hy hx)

end HTTrees
