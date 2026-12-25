module

public import HTTrees.TreeBranchDomains
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

/-- At every prefix in a nondecreasing-group-then-decreasing-group deletion
order, the branch rank has one of two endpoint lower bounds. No branch loses
more than one when its centre is deleted. -/
theorem first_branch_prefix_budget (S E : Finset I) (w : I)
    (A B : I → ℕ) {c m : ℕ}
    (hstep : A w≤B w+1) (hc : A w≤c+1)
    (h₁ : m≤c+∑ u∈S.erase w,A u) (h₂ : m≤∑ u∈S,B u)
    (hw : w∈S) (hgood : (∀ u∈S.erase w, u∈E → A u≤B u) ∨
      (B w<A w ∧ ∀ u∈S.erase w, u∉E → B u≤A u)) :
    m≤c+∑ u∈S.erase w, if u∈E then B u else A u := by
  rcases hgood with hgood | ⟨hbw,hbad⟩
  · exact h₁.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun u hu => by
      by_cases he : u∈E
      · simpa [he] using hgood u hu he
      · simp [he])) c)
  · have H : B w≤c := by omega
    rw [← Finset.sum_erase_add _ _ hw] at h₂
    have H' : (∑ u∈S.erase w,B u) ≤
        ∑ u∈S.erase w, if u∈E then B u else A u := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases he : u∈E
      · simp [he]
      · simpa [he] using hbad u hu he
    omega

end HTTrees
