module

public import HTTrees.TreeJ5InitialBelow
public import HTTrees.TreeJ7JumpExclusion

@[expose] public section

namespace HTTrees.Exterior

/-- If no point enters the excluded closed J5 band, and no step jumps
across it, the entire rank path stays strictly below the lower bound.
This does not require the ranks along the path to be monotone. -/
theorem second_path_stays_below (rank : ℕ→ℚ) (m : ℕ) {lo hi : ℚ}
    (hLoHi : lo≤hi) (hstart : rank 0<lo)
    (hBand : ∀ i≤m, lo≤rank i → rank i≤hi → False)
    (hJump : ∀ i<m, rank i<lo → hi<rank (i+1) → False) :
    ∀ i≤m, rank i<lo := by
  intro i
  induction i with
  | zero => intro _; exact hstart
  | succ i ih =>
    intro h
    have H := ih (by omega)
    by_contra! hL
    rcases le_or_gt (rank (i+1)) hi with hH | hH
    · exact hBand (i+1) h hL hH
    · exact hJump i (by omega) H hH

#print axioms second_path_stays_below

end HTTrees.Exterior
