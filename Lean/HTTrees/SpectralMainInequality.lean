module

public import HTTrees.SpectralAverage
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Two-term Cauchy in the form needed for the residual link/deletion
masses. No square-root implementation is needed if s supplies its value. -/
theorem spectral_reciprocal_lower {B C lam H J s T : F}
    (hB : 0<B) (hC : 0<C) (hH : H<1) (hJ : J<1)
    (hs : 0≤s) (hsq : s^2≤lam*B*C)
    (hT : B*(1-H)+C*(1-J)≤T) :
    (B+lam*C+2*s)/T-1-lam≤odds H+lam*odds J := by
  let p := B*(1-H)
  let q := C*(1-J)
  have p0 : 0<p := mul_pos hB (sub_pos.mpr hH)
  have q0 : 0<q := mul_pos hC (sub_pos.mpr hJ)
  have pq : 0<p+q := add_pos p0 q0
  have t0 : 0<T := pq.trans_le hT
  have sTerm : 0≤B*q^2+lam*C*p^2-2*s*p*q := by
    apply nonneg_of_mul_nonneg_right _ hB
    have E : B*(B*q^2+lam*C*p^2-2*s*p*q)=(B*q-s*p)^2+(lam*B*C-s^2)*p^2 := by ring
    rw [E]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _))
  have recip : (B+lam*C+2*s)/(p+q)≤B/p+lam*C/q := by
    apply (div_le_iff₀ pq).mpr
    have E : (B/p+lam*C/q)*(p+q)-(B+lam*C+2*s) =
        (B*q^2+lam*C*p^2-2*s*p*q)/(p*q) := by
      field_simp [p0.ne',q0.ne']
      ring
    exact sub_nonneg.mp (E.symm ▸ div_nonneg sTerm (mul_nonneg p0.le q0.le))
  have lamC : 0≤lam*C := by
    apply nonneg_of_mul_nonneg_right _ hB
    have E : B*(lam*C)=lam*B*C := by ring
    rw [E]
    exact (sq_nonneg _).trans hsq
  have cap : 0≤B+lam*C+2*s := by linarith only [hB,lamC,hs]
  have HT := (div_le_div_of_nonneg_left cap pq hT).trans recip
  have eH : B/p=1+odds H := by unfold odds; dsimp [p]; field_simp; ring
  have eJ : lam*C/q=lam*(1+odds J) := by unfold odds; dsimp [q]; field_simp; ring
  rw [eH,eJ] at HT
  linarith only [HT]

/-- G4: the projected density lower bounds force a lower bound
on the averaged simultaneous spectral expression. -/
theorem spectral_required_moment {B C A H J lam s V T W : F}
    (hB : 0<B) (hC : 0<C) (hA : A<1) (hH : H<1) (hJ : J<1)
    (hs : 0≤s) (hsq : s^2≤lam*B*C)
    (hV : 0≤V) (hVB : V<B) (hAV : V≤B*A)
    (hT : B*(1-H)+C*(1-J)≤T) (hW : 0≤W)
    (bound : odds A*(odds H+lam*odds J)≤W) :
    B*V/(B-V)*((B+lam*C+2*s)/T-1-lam)≤B*W := by
  let L := (B+lam*C+2*s)/T-1-lam
  have pos : 0<B-V := sub_pos.mpr hVB
  have oa : V/(B-V)≤odds A := by
    have AV : V/B≤A := (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hAV)
    have E : odds (V/B)=V/(B-V) := by unfold odds; field_simp
    rw [← E]
    exact odds_mono_below_one AV hA
  have mulEq : B*V/(B-V)*L=B*(V/(B-V)*L) := by ring
  change B*V/(B-V)*L≤B*W
  rw [mulEq]
  apply mul_le_mul_of_nonneg_left _ hB.le
  by_cases L0 : 0≤L
  · have low : L≤odds H+lam*odds J := spectral_reciprocal_lower hB hC hH hJ hs hsq hT
    exact ((mul_le_mul_of_nonneg_right oa L0).trans
      (mul_le_mul_of_nonneg_left low ((div_nonneg hV pos.le).trans oa))).trans bound
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hV pos.le) (le_of_not_ge L0)).trans hW

#print axioms spectral_reciprocal_lower
#print axioms spectral_required_moment

end HTTrees
