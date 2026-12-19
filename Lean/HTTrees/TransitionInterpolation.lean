module

public import HTTrees.TransitionCuts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem transition_upper_interpolated (U V G : ℚ → ℚ)
    (mU : Monotone U) (mV : Monotone V)
    {M betaMass secMass gs gu sIdx bIdx e : ℚ}
    (hM : M≤betaMass+secMass+min gs gu+2*e)
    (hU : betaMass≤U bIdx) (hV : secMass≤V sIdx)
    (hGs : gs≤G sIdx) (hGu : gu≤G bIdx) :
    let m := max sIdx bIdx
    M≤U m+V m+G m+2*e := by
  let m := max sIdx bIdx
  have H1 := hU.trans (mU (le_max_right sIdx bIdx))
  have H2 := hV.trans (mV (le_max_left sIdx bIdx))
  have H3 : min gs gu≤G m := by
    rcases le_total sIdx bIdx with h | h
    · simpa only [m,max_eq_right h] using (min_le_right gs gu).trans hGu
    · simpa only [m,max_eq_left h] using (min_le_left gs gu).trans hGs
  linarith only [hM,H1,H2,H3]

theorem transition_lower_interpolated (U V G AR BL : ℚ → ℚ)
    (mU : Monotone U) (mV : Monotone V) (mB : Monotone BL)
    {M betaMass secMass gs gu sIdx uIdx aIdx cap Aβ Bu threshold e : ℚ}
    (hM : M≤betaMass+secMass+min gs gu+2*e)
    (hU : betaMass≤U aIdx) (hV : secMass≤V sIdx)
    (hGs : gs≤G sIdx) (hGu : gu≤G uIdx)
    (hA : Aβ≤AR aIdx) (hB : Bu≤BL uIdx) (ha : aIdx≤cap)
    (hAB : Monotone (fun h => AR h+BL h)) (hcap : AR cap+BL cap≤threshold)
    (hlarge : threshold<Aβ+Bu) :
    let m := max sIdx uIdx
    M≤U m+V m+G m+2*e := by
  let m := max sIdx uIdx
  have hm : aIdx≤m := by
    by_contra hn
    have H := mB ((le_max_right sIdx uIdx).trans (lt_of_not_ge hn).le)
    have H' := hAB ha
    linarith only [hA,hB,H,H',hcap,hlarge]
  have H1 := hU.trans (mU hm)
  have H2 := hV.trans (mV (le_max_left sIdx uIdx))
  have H3 : min gs gu≤G m := by
    rcases le_total sIdx uIdx with h | h
    · simpa only [m,max_eq_right h] using (min_le_right gs gu).trans hGu
    · simpa only [m,max_eq_left h] using (min_le_left gs gu).trans hGs
  linarith only [hM,H1,H2,H3]

/-- Final scalar extraction in (T13). If the interpolation interval
starts at zero, only its positive endpoint is eligible. -/
theorem transition_integer_witness (T : ℕ → ℚ) {k : ℕ} {S e t pmin : ℚ}
    (ht0 : 0≤t) (ht1 : t≤1) (hp0 : 0<pmin) (hp1 : pmin≤1)
    (he : 0≤e) (hbase : T 0≤S) (hfrac : k=0 → pmin≤t)
    (H : S<(1-t)*T k+t*T (k+1)+2*e) :
    ∃ d : ℕ, 1≤d ∧ (d=k ∨ d=k+1) ∧ S-2*e/pmin<T d := by
  have Hdiv : 2*e≤2*e/pmin := (le_div_iff₀ hp0).mpr
    (by nlinarith only [mul_nonneg he (sub_nonneg.mpr hp1)])
  by_cases hk : k=0
  · subst k
    refine ⟨1,by omega,Or.inr rfl,?_⟩
    by_contra hn
    have h1 := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht0
    have h3 := (div_mul_cancel₀ (2*e) (ne_of_gt hp0))
    have h4 := mul_le_mul_of_nonneg_right (hfrac rfl) (show 0≤2*e/pmin by positivity)
    nlinarith only [H,h1,h2,h3,h4]
  · have H' : S-2*e<T k ∨ S-2*e<T (k+1) := by
      by_contra hn
      push_neg at hn
      have h1 := mul_le_mul_of_nonneg_left hn.1 (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left hn.2 ht0
      linarith only [H,h1,h2]
    rcases H' with h | h
    · exact ⟨k,by omega,Or.inl rfl,by linarith only [Hdiv,h]⟩
    · exact ⟨k+1,by omega,Or.inr rfl,by linarith only [Hdiv,h]⟩

#print axioms transition_upper_interpolated
#print axioms transition_lower_interpolated
#print axioms transition_integer_witness

end HTTrees.ForestAnalytic
