module

public import HTTrees.SpectralHarmonicDecomposition
public import HTTrees.SpectralScalarClosure
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace HTTrees

/-- Choose one rational lower bound for the square root that is strict
enough for both endpoint tests. This keeps the final graph proof over ℚ. -/
theorem spectral_rational_sqrt_between {C L₁ L₂ D₁ D₂ : ℚ}
    (hC : 0<C) (hD₁ : 0<D₁) (hD₂ : 0<D₂)
    (h₁ : L₁^2<D₁^2*C) (h₂ : L₂^2<D₂^2*C) :
    ∃ R : ℚ, 0 ≤ R ∧ R^2 ≤ C ∧ L₁<D₁*R ∧ L₂<D₂*R := by
  let c : ℝ := Real.sqrt (C:ℝ)
  have hc : 0<c := Real.sqrt_pos.mpr (by exact_mod_cast hC)
  have hc2 : c^2=(C:ℝ) := Real.sq_sqrt (by exact_mod_cast hC.le)
  have edge {L D : ℚ} (hD : 0<D) (h : L^2<D^2*C) : ((L/D:ℚ):ℝ)<c := by
    have d : 0<(D:ℝ) := by exact_mod_cast hD
    rw [Rat.cast_div]
    apply (div_lt_iff₀ d).mpr
    have H : (L:ℝ)^2<((D:ℝ)*c)^2 := by rw [mul_pow,hc2]; exact_mod_cast h
    by_contra! e
    exact (not_le_of_gt H) (pow_le_pow_left₀ (mul_nonneg d.le hc.le) (by simpa only [mul_comm] using e) 2)
  have h : ((max 0 (max (L₁/D₁) (L₂/D₂)):ℚ):ℝ) < c := by
    push_cast
    exact max_lt hc (max_lt (by simpa only [Rat.cast_div] using edge hD₁ h₁) (by simpa only [Rat.cast_div] using edge hD₂ h₂))
  obtain ⟨R,Rlo,Rhi⟩ := exists_rat_btwn h
  have E : max 0 (max (L₁/D₁) (L₂/D₂))<R := by exact_mod_cast Rlo
  have R0 : 0 ≤ R := (le_max_left _ _).trans E.le
  refine ⟨R,R0,?_,?_,?_⟩
  · have H := pow_le_pow_left₀ (show (0:ℝ) ≤ R by exact_mod_cast R0) Rhi.le 2
    rw [hc2] at H
    exact_mod_cast H
  · exact (div_lt_iff₀ hD₁).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt E)
      |>.trans_eq (mul_comm R D₁)
  · exact (div_lt_iff₀ hD₂).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt E)
      |>.trans_eq (mul_comm R D₂)

#print axioms spectral_rational_sqrt_between
end HTTrees
