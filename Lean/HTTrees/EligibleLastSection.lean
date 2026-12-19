module

public import HTTrees.EligibleColexInitialShadow

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem eligible_colex_initial_subset_of_card_le {B : Finset α} {S T : Finset (Finset α)} {s : ℕ}
    (hS : EligibleColexInitial B S s) (hT : EligibleColexInitial B T s)
    (h : S.card≤T.card) : S⊆T := by
  by_contra e
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp e
  have E : T⊆S := by
    intro y hy
    rcases le_total (toColex x) (toColex y) with l|l
    · exact False.elim (hx' (hT.2 y hy x (hS.1 hx) l))
    · exact hS.2 x hx y (hT.1 hy) l
  exact e (Finset.eq_of_subset_of_card_le E h).ge

/-- At the last coordinate, the two newly compressed sections are nested:
the compressed section containing that coordinate is contained in the
shadow of the compressed section omitting it. -/
theorem eligible_last_section_nested {B : Finset α} {X Y X' Y' : Finset (Finset α)} {s : ℕ}
    (hU : (eligibleSets univ B s).Nonempty) (hV : (eligibleSets univ B (s+1)).Nonempty)
    {b : α} (hb : b∈B) (hmin : ∀ a : α,b≤a)
    (hX : X⊆eligibleSets univ B s) (hY : Y⊆eligibleSets univ B (s+1))
    (hExt : ∀ x∈X,∀ y∈eligibleSets univ B (s+1),x⊆y → y∈Y)
    (hX' : EligibleColexInitial B X' s) (hY' : EligibleColexInitial B Y' (s+1))
    (hCX : X'.card=X.card) (hCY : Y'.card=Y.card) :
    X'⊆shadow Y' := by
  let Z := shadow Y'∩eligibleSets univ B s
  have Zinit : EligibleColexInitial B Z s := by
    have H := eligible_colex_initial_shadow_initial hY' hb hmin
    rw [Nat.add_sub_cancel] at H
    refine ⟨Finset.inter_subset_right,?_⟩
    intro x hx y hy hxy
    obtain ⟨hx',_⟩ := Finset.mem_inter.mp hx
    refine mem_inter.mpr ⟨?_,hy⟩
    obtain e|l := hxy.eq_or_lt
    · have eq := toColex.injective e
      exact eq ▸ hx'
    · exact H.2 hx' ⟨l,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2⟩
  have ZA : ∀ x∈Y',∀ y∈eligibleSets univ B s,y⊆x → y∈Z := by
    intro x hx y hy hsub
    have Xcard := (mem_powersetCard.mp (mem_filter.mp (hY'.1 hx)).1).2
    have Ycard := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    exact mem_inter.mpr ⟨mem_shadow_iff_exists_mem_card_add_one.mpr
      ⟨x,hx,hsub,by omega⟩,hy⟩
  have H := eligibleUpperShadow_density (Finset.subset_univ B) hU hV hX hY hExt
  have L := eligibleLowerShadow_density (Finset.subset_univ B) hU hV hY'.1 Zinit.1 ZA
  rw [hCY] at L
  have Upos : (0:ℚ)<(eligibleSets (univ : Finset α) B s).card := by exact_mod_cast Finset.card_pos.mpr hU
  have C : X'.card≤Z.card := by
    rw [hCX]
    exact_mod_cast (div_le_div_iff_of_pos_right Upos).mp (H.trans L)
  exact (eligible_colex_initial_subset_of_card_le hX' Zinit C).trans Finset.inter_subset_left

#print axioms eligible_last_section_nested

end HTTrees
