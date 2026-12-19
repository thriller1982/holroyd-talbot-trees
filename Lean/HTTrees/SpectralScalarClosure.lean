module

public import HTTrees.SpectralVariance

@[expose] public section

namespace HTTrees

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A quadratic with nonpositive leading coefficient is at least the
linear interpolation of its endpoint values. -/
theorem quadratic_pos_of_endpoints {A B C l u x : F} (hA : A≤0)
    (hl : l≤x) (hu : x≤u) (h0 : 0<A*l^2+B*l+C) (h1 : 0<A*u^2+B*u+C) :
    0<A*x^2+B*x+C := by
  by_cases e : l=u
  · have hx : x=l := le_antisymm (hu.trans_eq e.symm) hl
    simpa [hx] using h0
  have E : 0<u-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) e)
  have K : 0<(u-x)*(A*l^2+B*l+C)+(x-l)*(A*u^2+B*u+C) := by
    rcases eq_or_lt_of_le hl with H|H
    · subst x
      simp only [sub_self,zero_mul,add_zero]
      exact mul_pos E h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h0.le)
        (mul_pos (sub_pos.mpr H) h1)
  have D : (u-l)*(A*x^2+B*x+C) =
      (u-x)*(A*l^2+B*l+C)+(x-l)*(A*u^2+B*u+C) + (-A)*(u-l)*(x-l)*(u-x) := by ring
  have H := K.trans_le (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hA) E.le) (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)))
  rw [← D] at H
  exact pos_of_mul_pos_right H E.le

/-- Remainder used in the rational terminal certificate. The scalar
v is the target projected density's numerator, t the residual mass. -/
def spectralL (B C J lam v t : F) : F :=
  J*(B-v)*t-B*v*(B+lam*C-(1+lam)*t)

/-- Clear the denominators in G4. Endpoint square certificates imply
the strict reverse inequality everywhere in the selected x interval. -/
theorem spectral_test2_implies_reverse
    (B C J lam s v₀ t₀ l u x : F)
    (hs : 0≤s) (sq : s^2=lam*B*C) (hB : 0≤B)
    (hl : l≤x) (hu : x≤u) (hq : J≤(1+lam)*B)
    (hvL : 0≤v₀+l) (hvU : 0≤v₀+u)
    (hVL : spectralL B C J lam (v₀+l) (t₀+l)^2 <
      (2*B*(v₀+l))^2*(lam*B*C))
    (hVU : spectralL B C J lam (v₀+u) (t₀+u)^2 <
      (2*B*(v₀+u))^2*(lam*B*C))
    (ht : 0<t₀+x) (hv : v₀+x<B) :
    J < B*(v₀+x)/(B-(v₀+x))*((B+lam*C+2*s)/(t₀+x)-1-lam) := by
  have ends (z : F) (hz : 0≤v₀+z)
      (h : spectralL B C J lam (v₀+z) (t₀+z)^2 < (2*B*(v₀+z))^2*(lam*B*C)) :
      0<2*B*(v₀+z)*s-spectralL B C J lam (v₀+z) (t₀+z) := by
    let a := spectralL B C J lam (v₀+z) (t₀+z)
    let b := 2*B*(v₀+z)*s
    have H : a^2<b^2 := by rw [show b^2=(2*B*(v₀+z))^2*(lam*B*C) by dsimp [b]; rw [mul_pow,sq]]; exact h
    have hb : 0≤b := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) hz) hs
    have E : a<b := by
      by_contra! h
      exact (not_le_of_gt H) (pow_le_pow_left₀ hb h 2)
    exact sub_pos.mpr E
  let A := J-(1+lam)*B
  let W := 2*B*s+J*(t₀+v₀-B)+B*(B+lam*C-(1+lam)*(t₀+v₀))
  let Z := 2*B*v₀*s-spectralL B C J lam v₀ t₀
  have E (z : F) : 2*B*(v₀+z)*s-spectralL B C J lam (v₀+z) (t₀+z)=A*z^2+W*z+Z := by
    dsimp [spectralL,A,W,Z]
    ring
  have L := ends l hvL hVL
  have U := ends u hvU hVU
  rw [E] at L U
  have X := quadratic_pos_of_endpoints (sub_nonpos.mpr hq) hl hu L U
  rw [← E] at X
  have d : 0<B-(v₀+x) := sub_pos.mpr hv
  have Eq : B*(v₀+x)/(B-(v₀+x))*((B+lam*C+2*s)/(t₀+x)-1-lam)=
      (B*(v₀+x)*(B+lam*C+2*s-(1+lam)*(t₀+x)))/((B-(v₀+x))*(t₀+x)) := by
    field_simp
    ring
  rw [Eq]
  apply (lt_div_iff₀ (mul_pos d ht)).mpr
  unfold spectralL at X
  linarith only [X]

theorem spectral_rational_endpoints_imply_reverse
    (B C J lam s v₀ t₀ l u x : F)
    (hl : l≤x) (hu : x≤u) (hq : J≤(1+lam)*B)
    (hVL : spectralL B C J lam (v₀+l) (t₀+l)<2*B*(v₀+l)*s)
    (hVU : spectralL B C J lam (v₀+u) (t₀+u)<2*B*(v₀+u)*s)
    (ht : 0<t₀+x) (hv : v₀+x<B) :
    J < B*(v₀+x)/(B-(v₀+x))*((B+lam*C+2*s)/(t₀+x)-1-lam) := by
  let A := J-(1+lam)*B
  let W := 2*B*s+J*(t₀+v₀-B)+B*(B+lam*C-(1+lam)*(t₀+v₀))
  let Z := 2*B*v₀*s-spectralL B C J lam v₀ t₀
  have E (z : F) : 2*B*(v₀+z)*s-spectralL B C J lam (v₀+z) (t₀+z)=A*z^2+W*z+Z := by
    dsimp [spectralL,A,W,Z]
    ring
  have L := sub_pos.mpr hVL
  have U := sub_pos.mpr hVU
  rw [E] at L U
  have X := quadratic_pos_of_endpoints (sub_nonpos.mpr hq) hl hu L U
  rw [← E] at X
  have d : 0<B-(v₀+x) := sub_pos.mpr hv
  have Eq : B*(v₀+x)/(B-(v₀+x))*((B+lam*C+2*s)/(t₀+x)-1-lam)=
      (B*(v₀+x)*(B+lam*C+2*s-(1+lam)*(t₀+x)))/((B-(v₀+x))*(t₀+x)) := by
    field_simp
    ring
  rw [Eq]
  apply (lt_div_iff₀ (mul_pos d ht)).mpr
  unfold spectralL at X
  linarith only [X]

#print axioms spectral_rational_endpoints_imply_reverse
#print axioms quadratic_pos_of_endpoints
#print axioms spectral_test2_implies_reverse

end HTTrees
