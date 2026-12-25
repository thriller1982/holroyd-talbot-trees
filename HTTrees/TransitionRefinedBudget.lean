module

public import HTTrees.TransitionCuts

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem transition_refined_beta
    (A B C : ℚ → ℚ) (mA : Monotone A) (mB : Monotone B) (mC : Monotone C)
    {y x₁ u' z u s e : ℚ}
    (hy : y≤A z) (hx : x₁≤C s) (hu : u'≤B u+e) (hs : s≤2/3)
    (hlarge : A (2/3)+C (2/3)+B (2/3)+e<y+x₁+u') :
    2/3≤max z u := by
  by_contra hb
  have H := le_of_lt (lt_of_not_ge hb)
  have H1 := hy.trans (mA ((le_max_left z u).trans H))
  have H2 := mB ((le_max_right z u).trans H)
  have H3 := hx.trans (mC hs)
  linarith only [H1,H2,H3,hu,hlarge]

/-- Pull the candidate near-cut back to the exact intersection cut.
In the early-near branch the original exact W cut is necessarily late.
A rank-four fallback can instead move the near-cut to 2/3 at no error. -/
theorem transition_prepare_refined_errors
    (B I D : ℚ→ℚ) (mI : Monotone I) (mD : Monotone D)
    {u₀ t z x w i e error : ℚ}
    (hu₀ : 0≤u₀) (ht : 0≤t) (hz : z≤1) (ht1 : t≤1)
    (he : 0≤e) (herror : 0≤error)
    (hx₀ : x≤B u₀) (hi₀ : i≤I (1-u₀)) (hwz : w≤D (1-z))
    {ex ew : ℚ} (ex0 : 0≤ex) (ew0 : 0≤ew) (exe : ex≤e)
    (hxt : x≤B t+ex) (hwt : w≤D (1-t)+ew)
    (hb : 2/3≤max z (min u₀ t))
    (late : 2/3≤t → ex+ew≤error)
    (early : t<2/3 → ex≤error ∨ x≤B (2/3)) :
    ∃ beta u ex' ew' : ℚ, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧ z≤beta ∧
      0≤ex' ∧ 0≤ew' ∧ ex'≤e ∧ ex'+ew'≤error ∧
      x≤B u+ex' ∧ i≤I (1-u) ∧ w≤D (1-beta)+ew' := by
  by_cases h : 2/3≤t
  · let u := min u₀ t
    let beta := max z u
    have hu : u≤t := min_le_right _ _
    have hi := hi₀.trans (mI (sub_le_sub_left (min_le_left u₀ t) 1))
    have hx : x≤B u+ex := by
      rcases le_total u₀ t with H|H
      · rw [show u=u₀ from min_eq_left H]; linarith
      · simpa only [u,min_eq_right H] using hxt
    have hw : w≤D (1-beta)+ew := by
      rcases le_total z u with H|H
      · rw [show beta=u from max_eq_right H]
        exact hwt.trans (add_le_add (mD (sub_le_sub_left hu 1)) le_rfl)
      · rw [show beta=z from max_eq_left H]; linarith
    exact ⟨beta,u,ex,ew,hb,max_le hz (hu.trans ht1),le_min hu₀ ht,le_max_right _ _,le_max_left _ _,
      ex0,ew0,exe,late h,hx,hi,hw⟩
  have ht2 : t<2/3 := lt_of_not_ge h
  have hu : min u₀ t<2/3 := (min_le_right _ _).trans_lt ht2
  have hz2 : 2/3≤z := by
    rcases le_total z (min u₀ t) with H|H
    · rw [max_eq_right H] at hb; linarith
    · rwa [max_eq_left H] at hb
  rcases early ht2 with H|H
  · let u := min u₀ t
    have hi := hi₀.trans (mI (sub_le_sub_left (min_le_left u₀ t) 1))
    have hx : x≤B u+ex := by
      rcases le_total u₀ t with K|K
      · rw [show u=u₀ from min_eq_left K]; linarith
      · simpa only [u,min_eq_right K] using hxt
    exact ⟨z,u,ex,0,hz2,hz,le_min hu₀ ht,hu.le.trans hz2,le_rfl,ex0,le_rfl,exe,
      by simpa only [add_zero] using H,hx,hi,by simpa only [add_zero] using hwz⟩
  · let u := min u₀ (2/3)
    have hi := hi₀.trans (mI (sub_le_sub_left (min_le_left u₀ (2/3)) 1))
    have hx : x≤B u := by
      rcases le_total u₀ (2/3) with K|K
      · simpa only [u,min_eq_left K] using hx₀
      · simpa only [u,min_eq_right K] using H
    exact ⟨z,u,0,0,hz2,hz,le_min hu₀ (by norm_num),(min_le_right _ _).trans hz2,le_rfl,
      le_rfl,le_rfl,he,by simpa only [zero_add] using herror,by simpa only [add_zero] using hx,hi,
      by simpa only [add_zero] using hwz⟩

/-- Scalar T7 with a single combined error budget. T8 only needs the
original individual upper bound on the error in the U term. -/
theorem transition_central_cuts_refined
    (A B C D Et Eq P : ℚ → ℚ)
    (mA : Monotone (fun h => A h-Et h))
    (mC : Monotone (fun h => C h-P h))
    (mEt : Monotone Et) (mEq : Monotone Eq) (mP : Monotone P)
    {e error ex ew y w x0 x1 v' u' i' s u z beta : ℚ}
    (ex0 : 0≤ex) (exe : ex≤e) (herror : ex+ew≤error)
    (hs0 : 1/3≤s) (hs1 : s≤2/3) (hbeta : 2/3≤beta) (hz : z≤beta) (hub : u≤beta)
    (hy : y≤A z-Et z) (hw : w≤D (1-beta)+Eq (1-beta)+P (1-beta)+ew)
    (hx0 : x0≤B s-Eq s) (hx1 : x1≤C s-P s)
    (hv : v'≤B (1-s)+Et (1-s))
    (hu : u'≤B u+Et u+ex) (hi : i'≤B (1-u)-Eq (1-u))
    (hiu : x0+v'=u'+i')
    (hlarge : (A (2/3)-Et (2/3))+(C (2/3)-P (2/3))+
      (B (2/3)+Et (2/3))+e < y+x1+u') :
    y+w+x1+x0+v'≤ A beta+D (1-beta)+C s+
      min (B s+B (1-s)) (B u+B (1-u))+error ∧
    (u<2/3 → A (2/3)+B (2/3)<A beta+B u) := by
  have hyb := hy.trans (mA hz)
  have hc := hx1.trans (mC hs1)
  have hp := mP (show 1-beta≤s by linarith)
  have hets := mEt (show 1-s≤beta by linarith)
  have heqs := mEq (show 1-beta≤s by linarith)
  have hetu := mEt hub
  have hequ := mEq (sub_le_sub_left hub 1)
  refine ⟨?_,?_⟩
  · rcases min_choice (B s+B (1-s)) (B u+B (1-u)) with h | h
    · rw [h]
      linarith only [hyb,hw,hx1,hx0,hv,hp,hets,heqs,ex0,herror]
    · rw [h]
      linarith only [hyb,hw,hx1,hu,hi,hiu,hp,hetu,hequ,herror]
  · intro _
    linarith only [hyb,hc,hu,hlarge,hetu,exe]

#print axioms transition_prepare_refined_errors
#print axioms transition_central_cuts_refined

end HTTrees.ForestAnalytic
