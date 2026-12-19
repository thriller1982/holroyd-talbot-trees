module

public import HTTrees.SpectralAverage

@[expose] public section

namespace HTTrees

open scoped BigOperators

/-- The pointwise moment estimate used in G6, including u=0. -/
theorem spectral_z_lower {u v : ℚ} (hu : 0≤u) (hv : 0≤v)
    (h : u=0 ∨ v≤u) (hv1 : v<1) :
    let t := u/(1+u)
    let z := t*((u-v)/(1+u-v))
    (1+v)*t^2-v*t≤z := by
  rcases h with R|R
  · subst u; norm_num
  dsimp only
  have P : 0<(1+u:ℚ) := by linarith
  have Q : 0<(1+u-v:ℚ) := by linarith
  have E : u/(1+u)*((u-v)/(1+u-v))-((1+v)*(u/(1+u))^2-v*(u/(1+u))) =
      (u*v*(u-v))/((1+u)^2*(1+u-v)) := by
    field_simp [P.ne',Q.ne']
    ring
  exact sub_nonneg.mp (E.symm ▸ div_nonneg
    (mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr R)) (mul_nonneg (sq_nonneg _) Q.le))

/-- The G5 lower bound on b follows by averaging the G6 pointwise
estimate and applying the weighted second-moment inequality. -/
theorem spectral_b_lower {I : Type*} [LinearOrder I] (D : Finset I)
    (w t z : I→ℚ) (a b v : ℚ)
    (hw : ∀ i∈D, 0≤w i) (hv : 0≤v) (hb : 0<b)
    (ht : Antitone t) (h1 : ∑ i∈D,w i*t i=1)
    (h0 : ∑ i∈D,w i=b) (hZ : ∑ i∈D,w i*z i=a)
    (hPt : ∀ i∈D, (1+v)*(t i)^2-v*t i≤z i) :
    0<a+v ∧ (1+v)/(a+v)≤b := by
  have M (x : I) : w x * (-t x) * (-t x)=w x*(t x)^2 := by ring
  -- Express the product weight as the second moment.
  have S : 1≤b*(∑ i∈D,w i*(t i)^2) := by
    have H' := weighted_same_order_sum D w (fun x=>-t x) (fun x=>-t x) hw
      (fun _ _ h=>neg_le_neg (ht h)) (fun _ _ h=>neg_le_neg (ht h))
    change (∑ i∈D,w i*(-t i))*(∑ i∈D,w i*(-t i))≤
      (∑ i∈D,w i)*(∑ i∈D,w i*(-t i)*(-t i)) at H'
    have EQ : (∑ i∈D,w i*(-t i)*(-t i))=∑ i∈D,w i*(t i)^2 :=
      Finset.sum_congr rfl fun i _=>M i
    rw [EQ] at H'
    simp only [mul_neg,Finset.sum_neg_distrib,h1,h0,neg_mul,one_mul,neg_neg] at H' 
    exact H'
  have T := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (hPt i hi) (hw i hi))
  have A : (1+v)*(∑ i∈D,w i*(t i)^2)-v≤a := by
    have E (i : I) : w i*((1+v)*(t i)^2-v*t i)=(1+v)*(w i*(t i)^2)-v*(w i*t i) := by ring
    simp only [E,Finset.sum_sub_distrib,← Finset.mul_sum,h1,hZ,mul_one] at T
    exact T
  have B : 1+v≤b*(a+v) := by
    have H₁ := mul_le_mul_of_nonneg_left S (show 0≤1+v by positivity)
    have H₂ := mul_le_mul_of_nonneg_left (show (1+v)*(∑ i∈D,w i*(t i)^2)≤a+v by linarith) hb.le
    nlinarith only [H₁,H₂]
  have P : 0<a+v := pos_of_mul_pos_right ((show 0<1+v by positivity).trans_le B) hb.le
  exact ⟨P,(div_le_iff₀ P).mpr (by simpa only [mul_comm] using B)⟩

#print axioms spectral_z_lower
#print axioms spectral_b_lower

end HTTrees
