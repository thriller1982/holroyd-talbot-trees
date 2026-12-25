module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees

def lowerCumulative (p : ℕ→ℚ) (k : ℕ) : ℚ := ∑ x∈Finset.range k,p x

theorem lowerCumulative_zero (p : ℕ→ℚ) : lowerCumulative p 0=0 := by simp [lowerCumulative]

theorem lowerCumulative_succ (p : ℕ→ℚ) (k : ℕ) :
    lowerCumulative p (k+1)=lowerCumulative p k+p k := Finset.sum_range_succ _ _

theorem lowerCumulative_monotone {p : ℕ→ℚ} (hp : ∀ i,0≤p i) : Monotone (lowerCumulative p) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun i _ _ => hp i)

def intervalIntersectionMass (a b c d : ℚ) : ℚ := max 0 (min b d-max a c)

private theorem intervalIntersectionMass_eq_clip {a b c d : ℚ} (ab : a≤b) (cd : c≤d) :
    intervalIntersectionMass a b c d=min b (max a d)-min b (max a c) := by
  unfold intervalIntersectionMass
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem intervalIntersectionMass_comm (a b c d : ℚ) :
    intervalIntersectionMass a b c d=intervalIntersectionMass c d a b := by
  rw [intervalIntersectionMass,intervalIntersectionMass,min_comm b d,max_comm a c]

theorem intervalIntersectionMass_nonneg (a b c d : ℚ) :
    0≤intervalIntersectionMass a b c d := le_max_left _ _

theorem intervalIntersectionMass_eq_zero_left {a b c d : ℚ} (h : d≤a) :
    intervalIntersectionMass a b c d=0 := by
  apply max_eq_left
  exact sub_nonpos.mpr ((min_le_right _ _).trans (h.trans (le_max_left _ _)))

private theorem sum_consecutive_differences (F : ℕ→ℚ) (n : ℕ) :
    ∑ i∈Finset.range n,(F (i+1)-F i)=F n-F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; linarith

/-- Rational common-quantile coupling represented by intersection lengths,
so no continuous probability construction is needed. -/
def quantileCoupling (p q : ℕ→ℚ) (i j : ℕ) : ℚ :=
  intervalIntersectionMass (lowerCumulative p i) (lowerCumulative p (i+1))
    (lowerCumulative q j) (lowerCumulative q (j+1))

theorem quantileCoupling_row {p q : ℕ→ℚ} {n i : ℕ}
    (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j)
    (hP : lowerCumulative p n=1) (hQ : lowerCumulative q n=1) (hi : i<n) :
    ∑ j∈Finset.range n,quantileCoupling p q i j=p i := by
  let a := lowerCumulative p i
  let b := lowerCumulative p (i+1)
  have ab : a≤b := lowerCumulative_monotone hp (Nat.le_succ i)
  have a0 : 0≤a := by rw [← lowerCumulative_zero p]; exact lowerCumulative_monotone hp (Nat.zero_le i)
  have b1 : b≤1 := (lowerCumulative_monotone hp (Nat.succ_le_of_lt hi)).trans_eq hP
  calc
    _ = ∑ j∈Finset.range n,(min b (max a (lowerCumulative q (j+1)))-min b (max a (lowerCumulative q j))) := by
      apply Finset.sum_congr rfl
      intro j _
      exact intervalIntersectionMass_eq_clip ab (lowerCumulative_monotone hq (Nat.le_succ j))
    _ = b-a := by
      rw [sum_consecutive_differences (fun t => min b (max a (lowerCumulative q t))) n,hQ,lowerCumulative_zero,max_eq_right (ab.trans b1),min_eq_left b1,
        max_eq_left a0,min_eq_right ab]
    _ = p i := by dsimp only [a,b]; rw [lowerCumulative_succ]; linarith

theorem quantileCoupling_column {p q : ℕ→ℚ} {n j : ℕ}
    (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j)
    (hP : lowerCumulative p n=1) (hQ : lowerCumulative q n=1) (hj : j<n) :
    ∑ i∈Finset.range n,quantileCoupling p q i j=q j := by
  simpa only [quantileCoupling,intervalIntersectionMass_comm] using quantileCoupling_row hq hp hQ hP hj

theorem quantileCoupling_band {p q : ℕ→ℚ} (hp : ∀ i,0≤p i) (hq : ∀ j,0≤q j)
    (hDown : ∀ k,lowerCumulative q k≤lowerCumulative p k)
    (hUp : ∀ k,lowerCumulative p k≤lowerCumulative q (k+1)) :
    ∀ i j, (j<i ∨ i+1<j) → quantileCoupling p q i j=0 := by
  intro i j h
  rcases h with h|h
  · exact intervalIntersectionMass_eq_zero_left
      ((hDown (j+1)).trans (lowerCumulative_monotone hp (Nat.succ_le_of_lt h)))
  · unfold quantileCoupling
    rw [intervalIntersectionMass_comm]
    exact intervalIntersectionMass_eq_zero_left
      ((hUp (i+1)).trans (lowerCumulative_monotone hq (Nat.succ_le_of_lt h)))

#print axioms quantileCoupling_row
#print axioms quantileCoupling_band

end HTTrees
