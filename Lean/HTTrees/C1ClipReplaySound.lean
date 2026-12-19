module

public import HTTrees.C1ScalarReplay
public import HTTrees.C1CenterBounds

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

theorem c1_round_down_le (x : ℚ) : c1RoundDown x≤x := by
  apply (div_le_iff₀ (by norm_num : (0 : ℚ)<16777216)).mpr
  exact Rat.floor_le _

theorem c1_round_up_ge (x : ℚ) : x≤c1RoundUp x := by
  unfold c1RoundUp
  linarith only [c1_round_down_le (-x)]

def c1ClipCandidates (cs : Array C1ReplayCase) (j : ℕ) (d mlo L : ℚ) : List ℕ :=
  (List.range 15).filter (fun b =>
    (j == 15) || decide (L≤cs[b]!.H*cs[b]!.tau*(1-c1Hit b*d-c1Survive b*mlo/cs[j]!.tau)))

def c1ClipRawUpper (cs : Array C1ReplayCase) (j : ℕ) (d mlo L : ℚ) (forced : Bool) : ℚ :=
  let J := cs[j]!
  let cand := c1ClipCandidates cs j d mlo L
  let B := cand.foldl (fun a z => max a cs[z]!.tau) 1
  let X := L/B
  if j == 15 then J.H*(1-X)/(1+J.H) else
    let C := cand.foldl (fun a z => max a cs[z]!.E) (if 0<j then cs[15]!.E else 0)
    let G := max (c1Hit j*d + (if forced || j == 0 then c1Survive j*X else 0)) ((2-C)*X)
    let G := if 0<j then max G (d+2*X/3) else G
    J.H*(1-G)

def c1ClipRawLower (cs : Array C1ReplayCase) (j : ℕ) (t Rhi mhi U : ℚ) : ℚ :=
  (t-cs[j]!.E*U-Rhi*mhi)/(1-Rhi)

def c1ClipInitialUpper (cs : Array C1ReplayCase) (j : ℕ) (d : ℚ) : ℚ :=
  if j=15 then cs[j]!.H/(1+cs[j]!.H) else cs[j]!.H*(1-c1Hit j*d)

/-- Every successive terminating comparison in the replay is
incompatible with a surviving feasible interval. This proof refers
to the original checker, not a second implementation. -/
theorem c1_clip_replay_no_feasible {cs : Array C1ReplayCase} {j : ℕ}
    {d t Rhi mlo mhi x q A : ℚ}
    (hx : 0≤x) (hxhi : x<mhi) (hτ : 0≤cs[j]!.tau)
    (hAlo : mlo≤A) (hAup : A≤cs[j]!.tau*q)
    (hStart : q≤c1ClipInitialUpper cs j d)
    (hLower : ∀ U, q≤U → c1ClipRawLower cs j t Rhi mhi U≤x)
    (hCand : ∀ L≤x, ((c1ClipCandidates cs j d mlo L).isEmpty &&
      !(j == 15) && (j == 0 || decide (mhi≤d)))=false)
    (hUpper : ∀ L≤x, q≤c1ClipRawUpper cs j d mlo L (decide (mhi≤d))) :
    c1ClipStart cs j d t Rhi mlo mhi=false := by
  let forced := decide (mhi≤d)
  have noExit (U L : ℚ) (hU : q≤U) (hL : L≤x) : ¬(L≥mhi ∨ U*cs[j]!.tau<mlo) := by
    have W : mlo≤U*cs[j]!.tau := hAlo.trans (hAup.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hU hτ))
    exact not_or.mpr ⟨not_le_of_gt (hL.trans_lt hxhi),not_lt_of_ge W⟩
  have loop (fuel : ℕ) (U L : ℚ) (hU : q≤U) (hL : L≤x) :
      c1ClipTest cs j d t Rhi mlo mhi forced fuel U L=false := by
    induction fuel generalizing U L with
    | zero => rw [c1ClipTest,if_neg (noExit U L hU hL)]
    | succ k ih =>
      let U' := min U (c1RoundUp (c1ClipRawUpper cs j d mlo L forced))
      let L' := max L (c1RoundDown (c1ClipRawLower cs j t Rhi mhi U'))
      rw [c1ClipTest,if_neg (noExit U L hU hL)]
      change (if ((c1ClipCandidates cs j d mlo L).isEmpty && !(j == 15) &&
          (j == 0 || forced)) then true else c1ClipTest cs j d t Rhi mlo mhi forced k U' L')=false
      rw [hCand L hL]
      have hU' : q≤U' := le_min hU ((hUpper L hL).trans (c1_round_up_ge _))
      have hL' : L'≤x := max_le hL ((c1_round_down_le _).trans (hLower U' hU'))
      simpa using ih U' L' hU' hL'
  change c1ClipTest cs j d t Rhi mlo mhi forced 12 (c1ClipInitialUpper cs j d)
    (max 0 (c1RoundDown (c1ClipRawLower cs j t Rhi mhi (c1ClipInitialUpper cs j d))))=false
  exact loop 12 _ _ hStart (max_le hx ((c1_round_down_le _).trans (hLower _ hStart)))

#print axioms c1_clip_replay_no_feasible

end HTTrees.Exterior
