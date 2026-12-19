module

public import HTTrees.SpectralSmallSGridBounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def spectralSmallSGridCell (p q : ℚ) (i : ℕ) : Prop :=
  let c : ℚ := 1-p^3+q^2*(1+q)/120
  q^(2*i-2)+(17/4)*(((q+1/61)/(1-1/61))^i*q^(i-2))*
    (max 0 (c*(i:ℚ)-1))^2≤1+(17/4)*p^6

instance (p q : ℚ) (i : ℕ) : Decidable (spectralSmallSGridCell p q i) := by
  unfold spectralSmallSGridCell
  infer_instance

private theorem gridSmallSDeg70 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralSmallSGridCell p q 70 := by
  by_cases h0 : u≤(9144/10000)
  · exact ⟨(0/10000),(9144/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralSmallSGridCell,max_def]⟩
  by_cases h1 : u≤(9425/10000)
  · exact ⟨(9144/10000),(9425/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralSmallSGridCell,max_def]⟩
  by_cases h2 : u≤(9485/10000)
  · exact ⟨(9425/10000),(9485/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralSmallSGridCell,max_def]⟩
  exact ⟨(9485/10000),(9500/10000),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by norm_num [spectralSmallSGridCell,max_def]⟩
theorem spectralSmallSGridCover (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralSmallSGridCell p q 70 :=
  gridSmallSDeg70 u hl hh

#print axioms spectralSmallSGridCover
end HTTrees
