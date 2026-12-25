module

public import HTTrees.EligibleSectionRegions
public import HTTrees.EligibleShift

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {n : ℕ}

def NoImprovingEligibleCompression (D B : Finset (Fin n)) (r : ℕ)
    (F : Finset (Finset (Fin n))) : Prop :=
  ∀ G⊆eligibleSets D B r, G.card=F.card → (shadow G).card≤(shadow F).card →
    eligibleFamilyMeasure F≤eligibleFamilyMeasure G

theorem exists_noImprovingEligibleCompression {D B : Finset (Fin n)} {r : ℕ}
    {F : Finset (Finset (Fin n))} (hF : F⊆eligibleSets D B r) :
    ∃ G⊆eligibleSets D B r, G.card=F.card ∧ (shadow G).card≤(shadow F).card ∧
      NoImprovingEligibleCompression D B r G := by
  classical
  let S := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun G => G⊆eligibleSets D B r ∧ G.card=F.card ∧ (shadow G).card≤(shadow F).card)
  have fS : F∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF,rfl,le_rfl⟩
  obtain ⟨G,hG,hMin⟩ := Finset.exists_min_image S eligibleFamilyMeasure ⟨F,fS⟩
  obtain ⟨_,S₁,S₂,S₃⟩ := Finset.mem_filter.mp hG
  refine ⟨G,S₁,S₂,S₃,?_⟩
  intro H hH hC hSh
  exact hMin H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH,hC.trans S₂,hSh.trans S₃⟩)

theorem noImprovingEligibleCompression_shifted {D B : Finset (Fin n)} {r : ℕ}
    {F : Finset (Finset (Fin n))} (hF : F⊆eligibleSets D B r)
    (hB : BlockInitial D B) (hMin : NoImprovingEligibleCompression D B r F) :
    ∀ a∈D,∀ b,a<b → IsCompressed {a} {b} F := by
  intro a ha b hab
  by_contra h
  have E := hMin _ (eligible_family_singleShift ha hab hB.2 hF) (UV.card_compression _ _ _)
    (eligible_family_singleShift_shadow_le F a b)
  exact (not_lt_of_ge E) (eligible_family_singleShift_measure_lt F hab h)

theorem combineShadowSections_eq_self (F : Finset (Finset (Fin n))) (a : Fin n) :
    combineShadowSections (shadowSectionAway F a) (shadowSectionAt F a) a=F := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_shadowSectionAway.mp hx).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_shadowSectionAt.mp hy).2
  · intro hx
    by_cases h : a∈x
    · exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨x.erase a,mem_shadowSectionAt.mpr ⟨notMem_erase _ _,by rwa [insert_erase h]⟩,insert_erase h⟩))
    · exact mem_union.mpr (Or.inl (mem_shadowSectionAway.mpr ⟨hx,h⟩))

theorem eligibleFamilyMeasure_combine (A B : Finset (Finset (Fin n))) (a : Fin n)
    (hA : ∀ x∈A,a∉x) (hB : ∀ x∈B,a∉x) :
    eligibleFamilyMeasure (combineShadowSections A B a)=
      eligibleFamilyMeasure A+eligibleFamilyMeasure B+B.card*2^a.val := by
  classical
  have E : Disjoint A (B.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact hA _ hx (mem_insert_self _ _)
  have J : Set.InjOn (insert a : Finset (Fin n)→Finset (Fin n)) ↑B := by
    intro x hx y hy he
    have H := congrArg (fun z : Finset (Fin n) => z.erase a) he
    exact (by simpa only [erase_insert (hB x hx),erase_insert (hB y hy)] using H)
  unfold eligibleFamilyMeasure combineShadowSections
  rw [sum_union E,sum_image J]
  have K : (∑ x∈B,∑ b∈insert a x,(2:ℕ)^b.val)=∑ x∈B,((2:ℕ)^a.val+∑ b∈x,(2:ℕ)^b.val) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_insert (hB x hx)
  rw [K,sum_add_distrib,sum_const,nsmul_eq_mul]
  ac_rfl

theorem noImprovingEligibleCompression_sections
    {D B : Finset (Fin n)} {r : ℕ} {F X Y : Finset (Finset (Fin n))} {a : Fin n}
    (hMin : NoImprovingEligibleCompression D B r F)
    (hX : ∀ x∈X,a∉x) (hY : ∀ y∈Y,a∉y)
    (hCX : X.card=(shadowSectionAway F a).card) (hCY : Y.card=(shadowSectionAt F a).card)
    (hAway : (shadow X).card≤(shadow (shadowSectionAway F a)).card)
    (hAt : (shadow Y).card≤(shadow (shadowSectionAt F a)).card)
    (hNest : shadow X⊆Y ∨ Y⊆shadow X)
    (hElig : combineShadowSections X Y a⊆eligibleSets D B r)
    (hPotX : eligibleFamilyMeasure X≤eligibleFamilyMeasure (shadowSectionAway F a))
    (hPotY : eligibleFamilyMeasure Y≤eligibleFamilyMeasure (shadowSectionAt F a))
    (hStrictX : X≠shadowSectionAway F a → eligibleFamilyMeasure X<eligibleFamilyMeasure (shadowSectionAway F a))
    (hStrictY : Y≠shadowSectionAt F a → eligibleFamilyMeasure Y<eligibleFamilyMeasure (shadowSectionAt F a)) :
    X=shadowSectionAway F a ∧ Y=shadowSectionAt F a := by
  obtain ⟨Hc,Hs⟩ := replaceShadowSections_weakly_improves hX hY hCX hCY hAway hAt hNest
  have H := hMin _ hElig Hc Hs
  have E₀ : ∀ x∈shadowSectionAway F a,a∉x := fun x hx => (mem_shadowSectionAway.mp hx).2
  have E₁ : ∀ x∈shadowSectionAt F a,a∉x := fun x hx => (mem_shadowSectionAt.mp hx).1
  conv at H => lhs; rw [← combineShadowSections_eq_self F a,eligibleFamilyMeasure_combine _ _ _ E₀ E₁]
  rw [eligibleFamilyMeasure_combine _ _ _ hX hY,hCY] at H
  constructor
  · by_contra e
    have L := hStrictX e
    omega
  · by_contra e
    have L := hStrictY e
    omega

#print axioms noImprovingEligibleCompression_sections

end HTTrees
