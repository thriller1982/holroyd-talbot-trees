module

public import HTTrees.EligibleExceptionStructure
public import HTTrees.EligibleShadowInduction
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {n : ℕ}

def eligibleTopAnchor (p : Fin (n+1)) : Finset (Fin (n+1)) := insert (Fin.last n) (Iio p)

theorem eligibleTopAnchor_card (p : Fin (n+1)) (h : p<Fin.last n) :
    (eligibleTopAnchor p).card=p.val+1 := by
  rw [eligibleTopAnchor,card_insert_of_notMem (by simpa using not_lt_of_ge h.le),Fin.card_Iio]

theorem eligibleTopAnchor_minimum {p : Fin (n+1)} (h : p<Fin.last n)
    {Y : Finset (Fin (n+1))} (ha : Fin.last n∈Y) (hY : Y.card=p.val+1) :
    toColex (eligibleTopAnchor p)≤toColex Y := by
  by_contra! hL
  rw [toColex_lt_toColex_iff_exists_forall_lt] at hL
  obtain ⟨z,hz,hzy,hMax⟩ := hL
  have zl : z<p := by
    rcases mem_insert.mp hz with rfl|e
    · exact False.elim (hzy ha)
    · exact mem_Iio.mp e
  have hsub : ¬Y⊆eligibleTopAnchor p := fun e => hzy
    ((Finset.eq_of_subset_of_card_le e (by rw [eligibleTopAnchor_card p h,hY])).symm ▸ hz)
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hsub
  have pw : p≤w := le_of_not_gt (fun e => hw' (mem_insert_of_mem (mem_Iio.mpr e)))
  exact (not_lt_of_ge (zl.trans_le pw).le) (hMax w hw hw')

theorem eligible_lower_without_top_initial (B : Finset (Fin (n+1))) (r : ℕ) :
    ColexRelativeInitial (eligibleSets univ B r) (eligibleSets (univ.erase (Fin.last n)) B r) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨h,hB⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩,hB⟩
  · intro x hx y hy hyx
    obtain ⟨h,hB⟩ := mem_filter.mp hy
    have X := (mem_powersetCard.mp (mem_filter.mp hx).1).1
    have haX : Fin.last n∉x := fun e => notMem_erase _ _ (X e)
    have haY : Fin.last n∉y := fun e =>
      (not_lt_of_ge hyx) (eligible_colex_lt_of_top e haX (fun t _ => Fin.le_last t))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp h).2⟩,hB⟩
    exact fun z hz => mem_erase.mpr ⟨fun e => haY (e ▸ hz),mem_univ _⟩

#print axioms eligibleTopAnchor_minimum

end HTTrees
