module

public import HTTrees.ContinuedSmallCutCounts
public import HTTrees.ExteriorSmallNearUniform

@[expose] public section

namespace HTTrees.Exterior

open Finset

theorem smallRefinedError_rank_ge_five_late {k I : ℕ} (hk : 3≤k) (hI : I=0 ∨ I=2)
    {s x y : ℚ} (hs : 2/3≤s)
    (h : RefinedNearError (continuedBadCount (n:=2*k+2) k I s)
      (continuedBadCount (n:=2*k+2) (k+1) 3 (1-s)) x y) :
    max 0 x+max 0 y≤
      ((if I=2 then (2*k).choose (k-2) else (2*k+2).choose k : ℕ) : ℚ)+
        ((2*k-2).choose (k-3) : ℚ)+2 := by
  have E := continuedBadCount_le_choose (n:=2*k+2) (k:=k) (I:=I) (by omega) s
  have W := continuedBadCount_opposed_before_half hk (s:=1-s) (by linarith)
  have F : continuedBadCount (n:=2*k+2) k I s≤
      if I=2 then (2*k).choose (k-2) else (2*k+2).choose k := by
    rcases hI with rfl | rfl
    · simpa only [Nat.zero_le,if_true,Nat.sub_zero,show (0:ℕ)≠2 by decide,if_false] using E
    · simpa only [if_pos (show 2≤k by omega),if_true,show 2*k+2-2=2*k by omega] using E
  have F' : (continuedBadCount (n:=2*k+2) k I s : ℚ)≤
      ((if I=2 then (2*k).choose (k-2) else (2*k+2).choose k : ℕ) : ℚ) := by exact_mod_cast F
  have W' : (continuedBadCount (n:=2*k+2) (k+1) 3 (1-s) : ℚ)≤(2*k-2).choose (k-3) := by exact_mod_cast W
  linarith only [h.2,F',W']

theorem smallRefinedError_rank_ge_five_individual {k : ℕ} (hk : 3≤k)
    {s x y : ℚ}
    (h : RefinedNearError (continuedBadCount (n:=2*k+2) k 2 s)
      (continuedBadCount (n:=2*k+2) (k+1) 3 (1-s)) x y) :
    x≤((2*k).choose (k-2) : ℚ)+1 ∧ y≤((2*k).choose (k-2) : ℚ)+1 := by
  have E := continuedBadCount_le_choose (n:=2*k+2) (k:=k) (I:=2) (by omega) s
  have W := continuedBadCount_le_choose (n:=2*k+2) (k:=k+1) (I:=3) (by omega) (1-s)
  rw [if_pos (show 2≤k by omega),show 2*k+2-2=2*k by omega] at E
  rw [if_pos (show 3≤k+1 by omega),show 2*k+2-3=2*k-1 by omega,show k+1-3=k-2 by omega] at W
  have W' := W.trans (Nat.choose_le_choose (k-2) (show 2*k-1≤2*k by omega))
  apply refinedNearError_individual h <;> apply add_le_add _ le_rfl
  · exact_mod_cast E
  · exact_mod_cast W'

theorem smallRefinedError_rank_four_late_high {s x y : ℚ} (hs : 2/3≤s) (hs' : s≤1)
    (htop : s=1 → x≤0)
    (h : RefinedNearError (continuedBadCount (n:=6) 2 2 s)
      (continuedBadCount (n:=6) 3 2 (1-s)) x y) :
    max 0 x+max 0 y≤2 := by
  rw [continuedBadCount_rank3_below_third (by linarith : 1-s≤1/3),Nat.cast_zero] at h
  rcases eq_or_lt_of_le hs' with eq | lt
  · have E := continuedBadCount_le_choose (n:=6) (k:=2) (I:=2) (by decide) s
    have H : (continuedBadCount (n:=6) 2 2 s : ℚ)≤1 := by
      exact_mod_cast (show continuedBadCount (n:=6) 2 2 s≤1 from E)
    rw [max_eq_left (htop eq),zero_add]
    exact (le_max_right _ _).trans (h.1.trans (by rw [max_eq_left (by positivity)]; linarith))
  · rw [continuedBadCount_rank2_below_one lt,Nat.cast_zero] at h
    linarith only [h.2]

theorem smallRefinedError_rank_four_late_low {s x y : ℚ} (hs : 2/3≤s)
    (h : RefinedNearError (continuedBadCount (n:=6) 2 0 s)
      (continuedBadCount (n:=6) 3 2 (1-s)) x y) :
    max 0 x+max 0 y≤17 := by
  rw [continuedBadCount_rank3_below_third (by linarith : 1-s≤1/3),Nat.cast_zero] at h
  have E := continuedBadCount_le_choose (n:=6) (k:=2) (I:=0) (by decide) s
  have H : (continuedBadCount (n:=6) 2 0 s : ℚ)≤15 := by
    exact_mod_cast (show continuedBadCount (n:=6) 2 0 s≤15 from E)
  linarith only [h.2,H]

theorem smallRefinedError_rank_four_middle {s x y : ℚ} (hs : 1/2<s) (hs' : s<1)
    (h : RefinedNearError (continuedBadCount (n:=6) 2 2 s)
      (continuedBadCount (n:=6) 3 2 (1-s)) x y) :
    x≤1 ∧ y≤1 := by
  rw [continuedBadCount_rank2_below_one hs',continuedBadCount_rank3_below_half (by linarith : 1-s<1/2),
    Nat.cast_zero] at h
  exact refinedNearError_individual h (by norm_num) (by norm_num)

theorem smallRefinedError_rank_four_individual {s x y : ℚ}
    (h : RefinedNearError (continuedBadCount (n:=6) 2 2 s)
      (continuedBadCount (n:=6) 3 2 (1-s)) x y) :
    x≤5 ∧ y≤5 := by
  have E := continuedBadCount_le_choose (n:=6) (k:=2) (I:=2) (by decide) s
  have W := continuedBadCount_le_choose (n:=6) (k:=3) (I:=2) (by decide) (1-s)
  have E' : (continuedBadCount (n:=6) 2 2 s : ℚ)≤1 := by
    exact_mod_cast (show continuedBadCount (n:=6) 2 2 s≤1 from E)
  have W' : (continuedBadCount (n:=6) 3 2 (1-s) : ℚ)≤4 := by
    exact_mod_cast (show continuedBadCount (n:=6) 3 2 (1-s)≤4 from W)
  apply refinedNearError_individual h <;> linarith

#print axioms smallRefinedError_rank_ge_five_late
#print axioms smallRefinedError_rank_four_late_high

end HTTrees.Exterior
