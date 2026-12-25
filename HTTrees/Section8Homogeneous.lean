module

public import HTTrees.Section8Replay
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees.Section8

/-- Homogeneous evaluation avoids the limiting endpoint cases in the
manuscript's substitutions: y0/y1 and z0/z1 always sum to one. -/
def factorValue (b h v : Nat) (u w : ℚ) : ℚ :=
  let y0 := (b : ℚ)+1-6*u
  let y1 := 6*u-b
  let z0 := 1-61*w
  let z1 := 61*w
  (factor b h v 0 0 : ℚ)*y0*z0 + (factor b h v 0 1 : ℚ)*y0*z1 +
    (factor b h v 1 0 : ℚ)*y1*z0 + (factor b h v 1 1 : ℚ)*y1*z1

theorem factorValue_regular (b h v : Nat) (hv : v ≠ 14) (u w : ℚ) :
    factorValue b h v u w =
      if v < h ∧ h < 15 then 366*(u-v*w) else 366*(1-v*w) := by
  by_cases hh : v < h ∧ h < 15
  · simp only [factorValue,factor,ite_eq_right hv,ite_eq_left hh,Int.cast_sub,
      Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat]
    ring
  · simp only [factorValue,factor,ite_eq_right hv,ite_eq_right hh,Int.cast_sub,
      Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat]
    ring

theorem factorValue_last (b h : Nat) (u w : ℚ) :
    factorValue b h 14 u w = if h = 15 then 366*w*(1+u) else 366 := by
  by_cases hh : h = 15
  · simp [factorValue,factor,hh]
    ring
  · simp [factorValue,factor,hh]
    ring

theorem homogeneous_coordinates_nonnegative (b : Nat) (u w : ℚ)
    (hu₀ : (b : ℚ) ≤ 6*u) (hu₁ : 6*u ≤ (b : ℚ)+1) (hw₀ : 0 ≤ w) (hw₁ : 61*w ≤ 1) :
    0 ≤ (b : ℚ)+1-6*u ∧ 0 ≤ 6*u-b ∧ 0 ≤ 1-61*w ∧ 0 ≤ 61*w :=
  ⟨sub_nonneg.mpr hu₁,sub_nonneg.mpr hu₀,sub_nonneg.mpr hw₁,mul_nonneg (by decide) hw₀⟩

/-- The nonnegative homogeneous charts cover the entire rectangle, including
the boundaries at 1/6, 1/3 and 1/2. -/
theorem exists_homogeneous_chart {u w : ℚ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    ∃ b : Fin 3, 0 ≤ (b.val : ℚ)+1-6*u ∧ 0 ≤ 6*u-b.val ∧ 0 ≤ 1-61*w ∧ 0 ≤ 61*w := by
  by_cases h : u ≤ 1/6
  · exact ⟨0,homogeneous_coordinates_nonnegative 0 u w (by norm_num; linarith) (by norm_num; linarith) hw₀ (by linarith)⟩
  · have hh := lt_of_not_ge h
    by_cases h' : u ≤ 1/3
    · exact ⟨1,homogeneous_coordinates_nonnegative 1 u w (by norm_num; linarith) (by norm_num; linarith) hw₀ (by linarith)⟩
    · have hh' := lt_of_not_ge h'
      exact ⟨2,homogeneous_coordinates_nonnegative 2 u w (by norm_num; linarith) (by norm_num; linarith) hw₀ (by linarith)⟩

theorem regular_denominator_positive {w : ℚ} {v : Nat}
    (hv : v ≤ 13) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    0 < 366*(1-(v : ℚ)*w) := by
  have hv' : (v : ℚ) ≤ 13 := by exact_mod_cast hv
  have H := mul_le_mul_of_nonneg_right hv' hw₀
  linarith

open scoped BigOperators

/-- Each packed moment is obtained by multiplying the same positive
denominator by the corresponding falling-factorial moment. -/
theorem factorProduct_moment (b h : Nat) (hh : h ≤ 14) (u w : ℚ)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    (∏ v ∈ Finset.range 14, factorValue b h v u w) * factorValue b h 14 u w =
      ((∏ v ∈ Finset.range 14, 366*(1-(v : ℚ)*w)) * 366) *
        ∏ v ∈ Finset.range 14, if v < h then (u-v*w)/(1-v*w) else 1 := by
  have H (v : Nat) (hv : v ∈ Finset.range 14) : factorValue b h v u w =
      (366*(1-(v : ℚ)*w)) * (if v < h then (u-v*w)/(1-v*w) else 1) := by
    have hv' := Finset.mem_range.mp hv
    have hp := regular_denominator_positive (v := v) (by omega) hw₀ hw₁
    have hn : (1-(v : ℚ)*w) ≠ 0 := by
      intro he
      simp [he] at hp
    rw [factorValue_regular b h v (by omega)]
    by_cases h' : v < h
    · simp only [h',show h < 15 by omega,true_and,ite_true]
      field_simp [hn] <;> ring
    · simp [h']
  rw [factorValue_last b h u w,ite_eq_right (by omega),
    Finset.prod_congr rfl H,Finset.prod_mul_distrib]
  ring

theorem factorProduct_correction (b : Nat) (u w : ℚ) :
    (∏ v ∈ Finset.range 14, factorValue b 15 v u w) * factorValue b 15 14 u w =
      ((∏ v ∈ Finset.range 14, 366*(1-(v : ℚ)*w)) * 366) * (w*(1+u)) := by
  have H : (∏ v ∈ Finset.range 14, factorValue b 15 v u w) =
      ∏ v ∈ Finset.range 14, 366*(1-(v : ℚ)*w) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hv' := Finset.mem_range.mp hv
    rw [factorValue_regular b 15 v (by omega)]
    simp
  rw [H,factorValue_last b 15,ite_eq_left rfl]
  ring

#print axioms factorProduct_moment
#print axioms factorProduct_correction
#print axioms exists_homogeneous_chart
#print axioms factorValue_regular
#print axioms factorValue_last

end HTTrees.Section8
