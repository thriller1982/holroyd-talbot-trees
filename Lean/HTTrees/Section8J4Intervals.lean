module

public import HTTrees.Section8Rows
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace HTTrees.Section8

/-- The six closed J4 rows exhaust the first-covector band; no endpoint is omitted. -/
theorem j4_intervals_cover {d : ℚ} (hl : 430/1000≤d) (hu : d≤489/1000) :
    ∃ i : Fin 6, let row := j4[i.val]?.getD (0,0,0,0)
      (row.1:ℚ)/1000≤d ∧ d≤(row.2.1:ℚ)/1000 := by
  by_cases a : d≤440/1000
  · exact ⟨0,hl,a⟩
  by_cases b : d≤450/1000
  · exact ⟨1,(lt_of_not_ge a).le,b⟩
  by_cases c : d≤460/1000
  · exact ⟨2,(lt_of_not_ge b).le,c⟩
  by_cases e : d≤470/1000
  · exact ⟨3,(lt_of_not_ge c).le,e⟩
  by_cases f : d≤480/1000
  · exact ⟨4,(lt_of_not_ge e).le,f⟩
  exact ⟨5,(lt_of_not_ge f).le,hu⟩

theorem j4_upper_gt_start (i : Fin 6) :
    (8/10:ℚ)<((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000 := by
  fin_cases i <;> decide +kernel

#print axioms j4_intervals_cover
#print axioms j4_upper_gt_start

end HTTrees.Section8
