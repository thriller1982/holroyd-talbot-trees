module

public import HTTrees.EligibleBlockCompression

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {α : Type*} [LinearOrder α]

theorem eligibleSets_nonempty_of_bounds {D B : Finset α} {r : ℕ}
    (hB : B⊆D) (he : B.Nonempty) (hr : 0<r) (hD : r≤D.card) :
    (eligibleSets D B r).Nonempty := by
  obtain ⟨b,hb⟩ := he
  have bD := hB hb
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq (s:=D.erase b) (n:=r-1)
    (by rw [card_erase_of_mem bD]; omega)
  have noB : b∉S := fun h => notMem_erase _ _ (hS h)
  exact ⟨insert b S,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset_iff.mpr ⟨bD,hS.trans (erase_subset _ _)⟩,by rw [card_insert_of_notMem noB,hc]; omega⟩,
    ⟨b,mem_inter.mpr ⟨mem_insert_self _ _,hb⟩⟩⟩⟩

theorem eligible_last_section_nested_relative
    {D B : Finset α} {X Y X' Y' : Finset (Finset α)} {s : ℕ}
    (hU : (eligibleSets D B s).Nonempty) (hV : (eligibleSets D B (s+1)).Nonempty)
    (hB : BlockInitial D B)
    (hX : X⊆eligibleSets D B s) (hY : Y⊆eligibleSets D B (s+1))
    (hExt : ∀ x∈X,∀ y∈eligibleSets D B (s+1),x⊆y → y∈Y)
    (hX' : ColexRelativeInitial (eligibleSets D B s) X')
    (hY' : ColexRelativeInitial (eligibleSets D B (s+1)) Y')
    (hCX : X'.card=X.card) (hCY : Y'.card=Y.card) :
    X'⊆shadow Y' := by
  let Z := shadow Y'∩eligibleSets D B s
  have hU' := hU
  obtain ⟨x,hx⟩ := hU'
  obtain ⟨w,hw⟩ := (mem_filter.mp hx).2
  have wB := (mem_inter.mp hw).2
  have d0 : D.Nonempty := ⟨w,hB.1 wB⟩
  let b := D.min' d0
  have bD : b∈D := D.min'_mem _
  have bB : b∈B := by
    rcases (D.min'_le w (hB.1 wB)).eq_or_lt with E|E
    · change D.min' d0∈B
      rw [E]
      exact wB
    · exact hB.2 w wB b bD E
  have H := colexRelativeInitial_shadow_eligible hB.1 hY' bB (fun a ha => D.min'_le a ha)
  rw [Nat.add_sub_cancel] at H
  have zInit : ColexRelativeInitial (eligibleSets D B s) Z := by
    refine ⟨inter_subset_right,?_⟩
    intro x hx y hy hyx
    exact mem_inter.mpr ⟨H.2 x (mem_inter.mp hx).1 y (mem_filter.mp hy).1 hyx,hy⟩
  have ZA : ∀ x∈Y',∀ y∈eligibleSets D B s,y⊆x → y∈Z := by
    intro x hx y hy hsub
    have Xcard := (mem_powersetCard.mp (mem_filter.mp (hY'.1 hx)).1).2
    have Ycard := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    exact mem_inter.mpr ⟨mem_shadow_iff_exists_mem_card_add_one.mpr ⟨x,hx,hsub,by omega⟩,hy⟩
  have U := eligibleUpperShadow_density hB.1 hU hV hX hY hExt
  have V := eligibleLowerShadow_density hB.1 hU hV hY'.1 zInit.1 ZA
  rw [hCY] at V
  have pos : (0:ℚ)<(eligibleSets D B s).card := by exact_mod_cast Finset.card_pos.mpr hU
  have C : X'.card≤Z.card := by
    rw [hCX]
    exact_mod_cast (div_le_div_iff_of_pos_right pos).mp (U.trans V)
  exact (colexRelativeInitial_subset_of_card_le hX' zInit C).trans inter_subset_left

variable {n : ℕ}

theorem noImprovingEligibleCompression_top_sections
    {D B : Finset (Fin n)} {s : ℕ} {F : Finset (Finset (Fin n))}
    (hB : BlockInitial D B) (hF : F⊆eligibleSets D B (s+1))
    (hMin : NoImprovingEligibleCompression D B (s+1) F)
    {a : Fin n} (ha : a∈D) (haB : a∉B)
    (hTop : ∀ z∈D,z≤a) (hD : s+1≤(D.erase a).card) (hs : 0<s) (hB0 : B.Nonempty)
    (I₀ : EligibleShadowMinimum (D.erase a) B s)
    (I₁ : EligibleShadowMinimum (D.erase a) B (s+1)) :
    ColexRelativeInitial (eligibleSets (D.erase a) B (s+1)) (shadowSectionAway F a) ∧
      ColexRelativeInitial (eligibleSets (D.erase a) B s) (shadowSectionAt F a) := by
  let D' := D.erase a
  let U := shadowSectionAway F a
  let V := shadowSectionAt F a
  have EB : B.erase a=B := erase_eq_of_notMem haB
  have HB : BlockInitial D' B := EB ▸ blockInitial_erase hB a
  have hU : U⊆eligibleSets D' B (s+1) := EB ▸ eligibleSections_away_subset a hF
  have hV : V⊆eligibleSets D' B s := EB ▸ eligibleSections_at_eligible_subset haB hF
  obtain ⟨X,hX,hCx⟩ := colexRelativeInitial_exists _ (Finset.card_le_card hU)
  obtain ⟨Y,hY,hCy⟩ := colexRelativeInitial_exists _ (Finset.card_le_card hV)
  have XA : ∀ x∈X,a∉x := fun x hx e => notMem_erase _ _
    ((mem_powersetCard.mp (mem_filter.mp (hX.1 hx)).1).1 e)
  have YA : ∀ y∈Y,a∉y := fun y hy e => notMem_erase _ _
    ((mem_powersetCard.mp (mem_filter.mp (hY.1 hy)).1).1 e)
  have hShift := noImprovingEligibleCompression_shifted hF hB hMin
  have Ext (x : Finset (Fin n)) (hx : x∈V) (y : Finset (Fin n)) (hy : y∈eligibleSets D' B (s+1))
      (hsub : x⊆y) : y∈U := by
    have H := mem_shadowSectionAt.mp hx
    have hxC := (mem_powersetCard.mp (mem_filter.mp (hV hx)).1).2
    obtain ⟨hyD,hyC⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
    have Y : (y \ x).card=1 := by rw [card_sdiff_of_subset hsub,hyC,hxC,Nat.add_sub_cancel_left]
    obtain ⟨z,hz⟩ := card_eq_one.mp Y
    have Z : z∈y \ x := by rw [hz]; exact mem_singleton_self _
    obtain ⟨zy,zx⟩ := mem_sdiff.mp Z
    have zD : z∈D := mem_of_mem_erase (hyD zy)
    have za : z≠a := (mem_erase.mp (hyD zy)).1
    have zaL := (hTop z zD).lt_of_ne za
    have Hc : compress ({z} : Finset (Fin n)) ({a} : Finset (Fin n)) (insert a x : Finset (Fin n))=y := by
      have P : Disjoint ({z} : Finset (Fin n)) (insert a x) := by simpa [za,zx]
      have Q : ({a} : Finset (Fin n))⊆insert a x := singleton_subset_iff.mpr (mem_insert_self _ _)
      rw [compress_of_disjoint_of_le P Q]
      have K : (insert a x∪{z}) \ {a}=x∪{z} := by
        ext t
        simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
        constructor
        · intro ⟨u,v⟩
          rcases u with (e|e)|e
          · exact False.elim (v e)
          · exact Or.inl e
          · exact Or.inr e
        · rintro (e|e)
          · exact ⟨Or.inl (Or.inr e),fun k => H.1 (k ▸ e)⟩
          · exact ⟨Or.inr e,fun k => za (e.symm.trans k)⟩
      rw [K,← hz,union_comm,sdiff_union_of_subset hsub]
    have Hp := compress_mem_compression (u:=({z} : Finset (Fin n))) (v:=({a} : Finset (Fin n))) H.2
    rw [(hShift z zD a zaL).eq,Hc] at Hp
    exact mem_shadowSectionAway.mpr ⟨Hp,fun e => notMem_erase _ _ (hyD e)⟩
  change s+1≤D'.card at hD
  have nest : Y⊆shadow X := eligible_last_section_nested_relative
    (eligibleSets_nonempty_of_bounds HB.1 hB0 hs (Nat.le_of_succ_le hD))
    (eligibleSets_nonempty_of_bounds HB.1 hB0 (by omega) hD) HB hV hU Ext hY hX hCy hCx
  have Ypow : Y⊆D'.powersetCard s := fun y hy => (mem_filter.mp (hY.1 hy)).1
  have C := noImprovingEligibleCompression_sections hMin XA YA hCx hCy
    (I₁ U hU X hX hCx.le) (I₀ V hV Y hY hCy.le) (Or.inr nest)
    (eligibleSections_combine_subset ha (EB.symm ▸ hX.1) Ypow (Or.inr (EB.symm ▸ hY.1)))
    (colexRelativeInitial_measure_le hX hU hCx) (colexRelativeInitial_measure_le hY hV hCy)
    (fun e => hX.sum_bits_lt_of_ne hU hCx e) (fun e => hY.sum_bits_lt_of_ne hV hCy e)
  rw [← C.1,← C.2]
  exact ⟨hX,hY⟩

#print axioms noImprovingEligibleCompression_top_sections

end HTTrees
