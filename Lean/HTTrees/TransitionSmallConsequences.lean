module

public import HTTrees.TransitionSmallEndpoint

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem transitionSmallGap_of_affine {r d mode l : ℕ} {a M Q Y : ℚ}
    (hm : mode<3) (hY : 0≤Y)
    (hYQ : mode=1 → Y≤Q) (hYsmall : mode=2 → Y≤45/100)
    (hM0 : mode=0 → M≤(l : ℚ)/100*a+transitionIntercept r d 1 l r)
    (hM12 : M≤(l : ℚ)/100*a+transitionIntercept r d 0 l r+
      (transitionIntercept r d 1 l r-transitionIntercept r d 0 l r)*Y) :
    (transitionSmallBC r d mode l).1*Q-(l : ℚ)/100*a-(transitionSmallBC r d mode l).2 ≤ Q-M := by
  let c0 := transitionIntercept r d 0 l r
  let c1 := transitionIntercept r d 1 l r
  let D := max (c1-c0) 0
  have H := hM12.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left (c1-c0) 0) hY) _)
  have hD : 0≤D := le_max_right _ _
  interval_cases mode
  · have H0 := hM0 rfl
    simp [transitionSmallBC]
    linarith
  · have HQ := mul_le_mul_of_nonneg_left (hYQ rfl) hD
    change M≤(l : ℚ)/100*a+c0+D*Y at H
    change (1-D)*Q-(l : ℚ)/100*a-c0≤Q-M
    linarith only [H,HQ]
  · have HQ := mul_le_mul_of_nonneg_left (hYsmall rfl) hD
    change M≤(l : ℚ)/100*a+c0+D*Y at H
    change (1:ℚ)*Q-(l : ℚ)/100*a-(c0+(45/100)*D)≤Q-M
    linarith only [H,HQ]

/-- From checked finite slopes and the two analytic lower bounds on Q,
the transition gaps follow on the entire admissible interval of a. -/
theorem transitionSmall_rank_gap {r d mode : ℕ} {rows : Array (Array Nat)}
    {a M Q Y : ℚ} (hcheck : transitionSmallRankCheck r rows=true)
    (hr : 4≤r) (hd : 1≤d) (hd' : d≤r) (hm : mode<3) (hmode : mode=0 → d=r)
    (ha : 0≤a) (haA : a≤transitionSmallA r)
    (hq0 : 1/(1+a+4/(27*((r : ℚ)-1)))≤Q)
    (hq1 : 29/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q)
    (hY : 0≤Y) (hYQ : mode=1 → Y≤Q) (hYsmall : mode=2 → Y≤45/100)
    (hM0 : ∀ (l : ℕ), l≤250 → mode=0 → M≤(l : ℚ)/100*a+transitionIntercept r d 1 l r)
    (hM12 : ∀ (l : ℕ), l≤250 → M≤(l : ℚ)/100*a+transitionIntercept r d 0 l r+
      (transitionIntercept r d 1 l r-transitionIntercept r d 0 l r)*Y)
    (hP : 0≤transitionP r) :
    (transitionSmallError r mode : ℚ) <
      (Q-M)*(if mode=1 then transitionP r*transitionEta r else transitionP r) := by
  let scale := if mode=1 then transitionP r*transitionEta r else transitionP r
  have hscale : 0≤scale := by
    have hrq : (4 : ℚ)≤r := by exact_mod_cast hr
    have he : 0≤transitionEta r := by unfold transitionEta; exact div_nonneg (by linarith) (by linarith)
    dsimp [scale]
    split <;> positivity
  change _ < (Q-M)*scale
  by_cases hL : a≤transitionSmallL r
  · obtain ⟨l,hl,hb,H⟩ := transitionSmallRankCheck_extract hcheck hd hd' hm (side:=0) (by decide)
      hmode (by omega)
    have E := (transitionSmallGap_lower hr ha hL hb hq0).trans
      (transitionSmallGap_of_affine hm hY hYQ hYsmall (hM0 l hl) (hM12 l hl))
    exact H.trans_le (mul_le_mul_of_nonneg_right E hscale)
  · have h29 : (29/100 : ℚ)≤a := by
      unfold transitionSmallL at hL
      by_contra hn
      exact hL (le_min haA (le_of_not_ge hn))
    have h29A := h29.trans haA
    obtain ⟨l,hl,hb,H⟩ := transitionSmallRankCheck_extract hcheck hd hd' hm (side:=1) (by decide)
      hmode (fun _ => h29A)
    have E := (transitionSmallGap_upper (le_of_not_ge hL) haA hb (hq1 h29)).trans
      (transitionSmallGap_of_affine hm hY hYQ hYsmall (hM0 l hl) (hM12 l hl))
    exact H.trans_le (mul_le_mul_of_nonneg_right E hscale)

#print axioms transitionSmall_rank_gap

end HTTrees.ForestAnalytic
