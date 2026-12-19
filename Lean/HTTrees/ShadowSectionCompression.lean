module

public import Mathlib.Combinatorics.SetFamily.Shadow

@[expose] public section

namespace HTTrees

open Finset

variable {α : Type*} [DecidableEq α]

def shadowSectionAway (F : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  F.filter (fun x => a∉x)

def shadowSectionAt (F : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  (F.filter (fun x => a∈x)).image (fun x => x.erase a)

theorem mem_shadowSectionAway {F : Finset (Finset α)} {a : α} {x : Finset α} :
    x∈shadowSectionAway F a ↔ x∈F ∧ a∉x := Finset.mem_filter

theorem mem_shadowSectionAt {F : Finset (Finset α)} {a : α} {x : Finset α} :
    x∈shadowSectionAt F a ↔ a∉x ∧ insert a x∈F := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨H,K⟩ := Finset.mem_filter.mp hy
    exact ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase K]⟩
  · rintro ⟨h,H⟩
    exact Finset.mem_image.mpr ⟨insert a x,Finset.mem_filter.mpr ⟨H,Finset.mem_insert_self _ _⟩,
      by rw [Finset.erase_insert h]⟩

theorem shadowSectionAway_shadow (F : Finset (Finset α)) (a : α) :
    shadowSectionAway (shadow F) a=shadow (shadowSectionAway F a)∪shadowSectionAt F a := by
  ext x
  rw [mem_shadowSectionAway,mem_union,mem_shadowSectionAt,mem_shadow_iff_insert_mem,
    mem_shadow_iff_insert_mem]
  constructor
  · rintro ⟨⟨b,hb,hF⟩,ha⟩
    by_cases h : a=b
    · exact Or.inr ⟨ha,h ▸ hF⟩
    · exact Or.inl ⟨b,hb, mem_shadowSectionAway.mpr ⟨hF,fun e => (Finset.mem_insert.mp e).elim h ha⟩⟩
  · rintro (⟨b,hb,hF⟩|⟨ha,hF⟩)
    · obtain ⟨H,K⟩ := mem_shadowSectionAway.mp hF
      exact ⟨⟨b,hb,H⟩,fun e => K (Finset.mem_insert_of_mem e)⟩
    · exact ⟨⟨a,ha,hF⟩,ha⟩

theorem shadowSectionAt_shadow (F : Finset (Finset α)) (a : α) :
    shadowSectionAt (shadow F) a=shadow (shadowSectionAt F a) := by
  ext x
  rw [mem_shadowSectionAt,mem_shadow_iff_insert_mem,mem_shadow_iff_insert_mem]
  constructor
  · rintro ⟨ha,b,hb,hF⟩
    have H : b≠a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
    have I : a∉insert b x := fun e => (Finset.mem_insert.mp e).elim H.symm ha
    refine ⟨b,fun h => hb (Finset.mem_insert_of_mem h),mem_shadowSectionAt.mpr ⟨I,?_⟩⟩
    rwa [Finset.insert_comm]
  · rintro ⟨b,hb,hF⟩
    obtain ⟨ha,H⟩ := mem_shadowSectionAt.mp hF
    refine ⟨fun h => ha (Finset.mem_insert_of_mem h),b,?_,?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with e|e
      · exact ha (e ▸ Finset.mem_insert_self _ _)
      · exact hb e
    · rwa [Finset.insert_comm]

theorem shadowSection_card (F : Finset (Finset α)) (a : α) :
    (shadowSectionAway F a).card+(shadowSectionAt F a).card=F.card := by
  have E := Finset.card_filter_add_card_filter_not (s:=F) (p:=fun x => a∈x)
  have I : Set.InjOn (fun x : Finset α => x.erase a) ↑(F.filter (fun x => a∈x)) := by
    intro x hx y hy h
    change x.erase a=y.erase a at h
    rw [← Finset.insert_erase (Finset.mem_filter.mp hx).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hy).2,h]
  rw [shadowSectionAt,Finset.card_image_of_injOn I,shadowSectionAway,add_comm]
  exact E

theorem shadow_card_from_sections (F : Finset (Finset α)) (a : α) :
    (shadow F).card=(shadow (shadowSectionAway F a)∪shadowSectionAt F a).card+
      (shadow (shadowSectionAt F a)).card := by
  have H := shadowSection_card (shadow F) a
  rwa [shadowSectionAway_shadow,shadowSectionAt_shadow,eq_comm] at H

/-- Sufficient local criterion for an allowed section compression.
The new two parts of the shadow away from the split position must
be nested, so their union pays only the larger size. -/
theorem shadow_card_section_compression {F G : Finset (Finset α)} (a : α)
    (hAway : (shadow (shadowSectionAway G a)).card≤(shadow (shadowSectionAway F a)).card)
    (hAt : (shadowSectionAt G a).card≤(shadowSectionAt F a).card)
    (hAtShadow : (shadow (shadowSectionAt G a)).card≤(shadow (shadowSectionAt F a)).card)
    (hNested : shadow (shadowSectionAway G a)⊆shadowSectionAt G a ∨
      shadowSectionAt G a⊆shadow (shadowSectionAway G a)) :
    (shadow G).card≤(shadow F).card := by
  rw [shadow_card_from_sections G a,shadow_card_from_sections F a]
  apply Nat.add_le_add _ hAtShadow
  rcases hNested with h|h
  · rw [Finset.union_eq_right.mpr h]
    exact hAt.trans (Finset.card_le_card Finset.subset_union_right)
  · rw [Finset.union_eq_left.mpr h]
    exact hAway.trans (Finset.card_le_card Finset.subset_union_left)

def combineShadowSections (A B : Finset (Finset α)) (a : α) : Finset (Finset α) :=
  A∪B.image (insert a)

theorem combineShadowSections_away (A B : Finset (Finset α)) (a : α)
    (hA : ∀ x∈A,a∉x) : shadowSectionAway (combineShadowSections A B a) a=A := by
  ext x
  rw [mem_shadowSectionAway]
  constructor
  · rintro ⟨h,hx⟩
    rcases Finset.mem_union.mp h with h|h
    · exact h
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact False.elim (hx (Finset.mem_insert_self _ _))
  · exact fun h => ⟨Finset.mem_union.mpr (Or.inl h),hA x h⟩

theorem combineShadowSections_at (A B : Finset (Finset α)) (a : α)
    (hA : ∀ x∈A,a∉x) (hB : ∀ x∈B,a∉x) :
    shadowSectionAt (combineShadowSections A B a) a=B := by
  ext x
  rw [mem_shadowSectionAt]
  constructor
  · rintro ⟨hx,h⟩
    rcases Finset.mem_union.mp h with h|h
    · exact False.elim (hA _ h (Finset.mem_insert_self _ _))
    · obtain ⟨y,hy,H⟩ := Finset.mem_image.mp h
      have E := congrArg (fun z => z.erase a) H
      simp only [Finset.erase_insert hx,Finset.erase_insert (hB y hy)] at E
      exact E ▸ hy
  · exact fun h => ⟨hB x h,Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h))⟩

theorem replaceShadowSections_weakly_improves {F A B : Finset (Finset α)} {a : α}
    (hA : ∀ x∈A,a∉x) (hB : ∀ x∈B,a∉x)
    (ha : A.card=(shadowSectionAway F a).card)
    (hb : B.card=(shadowSectionAt F a).card)
    (hAway : (shadow A).card≤(shadow (shadowSectionAway F a)).card)
    (hAt : (shadow B).card≤(shadow (shadowSectionAt F a)).card)
    (hNested : shadow A⊆B ∨ B⊆shadow A) :
    (combineShadowSections A B a).card=F.card ∧
      (shadow (combineShadowSections A B a)).card≤(shadow F).card := by
  have E := combineShadowSections_away A B a hA
  have H := combineShadowSections_at A B a hA hB
  have G := shadowSection_card (combineShadowSections A B a) a
  rw [E,H,ha,hb,shadowSection_card] at G
  refine ⟨G.symm,shadow_card_section_compression a ?_ ?_ ?_ ?_⟩
  · rwa [E]
  · rw [H,hb]
  · rwa [H]
  · rwa [E,H]

#print axioms replaceShadowSections_weakly_improves

#print axioms shadow_card_section_compression

end HTTrees
