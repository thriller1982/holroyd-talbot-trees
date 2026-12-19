module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees.ForestAnalytic

/-- Scalar consequences (T7) and (T8) of the common cuts in (T5).
The two pieces of the homology correction have their own continuations. -/
theorem transition_central_cuts
    (A B C D Et Eq P : ℚ → ℚ)
    (mA : Monotone (fun h => A h-Et h))
    (mB : Monotone (fun h => B h+Et h))
    (mC : Monotone (fun h => C h-P h))
    (mD : Monotone (fun h => D h+Eq h+P h))
    (mEt : Monotone Et) (mEq : Monotone Eq) (mP : Monotone P)
    {e y w x0 x1 v' u' i' s u z : ℚ}
    (he : 0≤e) (hs0 : 1/3≤s) (hs1 : s≤2/3)
    (hy : y≤A z-Et z) (hwz : w≤D (1-z)+Eq (1-z)+P (1-z))
    (hx0 : x0≤B s-Eq s) (hx1 : x1≤C s-P s)
    (hv : v'≤B (1-s)+Et (1-s))
    (hu : u'≤B u+Et u+e) (hi : i'≤B (1-u)-Eq (1-u))
    (hwu : w≤D (1-u)+Eq (1-u)+P (1-u)+e)
    (hiu : x0+v'=u'+i')
    (hlarge : (A (2/3)-Et (2/3))+(C (2/3)-P (2/3))+
      (B (2/3)+Et (2/3))+e < y+x1+u') :
    let beta := max z u
    2/3≤beta ∧
    y+w+x1+x0+v'≤ A beta+D (1-beta)+C s+
      min (B s+B (1-s)) (B u+B (1-u))+2*e ∧
    (u<2/3 → A (2/3)+B (2/3)<A beta+B u) := by
  let beta := max z u
  change 2/3≤beta ∧ _ ∧ _
  have hzb : z≤beta := le_max_left _ _
  have hub : u≤beta := le_max_right _ _
  have hyb := hy.trans (mA hzb)
  have hc := hx1.trans (mC hs1)
  have hbeta : 2/3≤beta := by
    by_contra hb
    have H := le_of_lt (lt_of_not_ge hb)
    have H1 := hyb.trans (mA H)
    have H2 := mB (hub.trans H)
    linarith only [H1,H2,hc,hu,hlarge]
  have hw : w≤D (1-beta)+Eq (1-beta)+P (1-beta)+e := by
    rcases le_total z u with h | h
    · simpa only [beta,max_eq_right h] using hwu
    · have h' : w≤D (1-z)+Eq (1-z)+P (1-z)+e := by linarith only [hwz,he]
      simpa only [beta,max_eq_left h] using h'
  have hp := mP (show 1-beta≤s by linarith)
  have hets := mEt (show 1-s≤beta by linarith)
  have heqs := mEq (show 1-beta≤s by linarith)
  have hetu := mEt hub
  have hequ := mEq (show 1-beta≤1-u by linarith)
  refine ⟨hbeta,?_,?_⟩
  · rcases min_choice (B s+B (1-s)) (B u+B (1-u)) with h | h
    · rw [h]
      linarith only [hyb,hw,hx1,hx0,hv,hp,hets,heqs,he]
    · rw [h]
      linarith only [hyb,hw,hx1,hu,hi,hiu,hp,hetu,hequ]
  · intro _
    linarith only [hyb,hc,hu,hlarge,hetu]

/-- Comparison (T6), before any choices of an alternating-prefix depth.
The upper bound on the other projected mass is only used in the small-y case. -/
theorem transition_large_cut_comparison
    (A D W : ℚ → ℚ) (mA : Monotone A) (mD : Monotone D) (mW : Monotone W)
    {y x w z u e : ℚ} (he : 0≤e) (hy : y≤A z) (hw : w≤D (1-z))
    (hx : x≤W u+e) (hwu : w≤D (1-u)+e)
    (hlarge : A (2/3)+W (2/3)+e<y+x) :
    w≤D (1/3)+e := by
  by_cases hy0 : y≤A (2/3)
  · have hu : 2/3≤u := by
      by_contra hc
      have H := mW (le_of_lt (lt_of_not_ge hc))
      linarith only [hlarge,hx,hy0,H]
    have H := mD (show 1-u≤1/3 by linarith)
    linarith only [hwu,H]
  · have hz : 2/3≤z := by
      by_contra hc
      exact hy0 (hy.trans (mA (le_of_lt (lt_of_not_ge hc))))
    have H := mD (show 1-z≤1/3 by linarith)
    linarith only [hw,H,he]

#print axioms transition_central_cuts
#print axioms transition_large_cut_comparison

end HTTrees.ForestAnalytic
