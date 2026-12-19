module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Order by nonnegative coefficients, on rational formal series. -/
def CoeffNN (p : ℚ⟦X⟧) : Prop := ∀ n : ℕ, 0 ≤ coeff n p

theorem CoeffNN.add {p q : ℚ⟦X⟧} (hp : CoeffNN p) (hq : CoeffNN q) : CoeffNN (p+q) := by
  intro n
  exact (by simpa only [map_add] using add_nonneg (hp n) (hq n))

theorem CoeffNN.mul {p q : ℚ⟦X⟧} (hp : CoeffNN p) (hq : CoeffNN q) : CoeffNN (p*q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ab _ => mul_nonneg (hp ab.1) (hq ab.2)

theorem coeffNN_zero : CoeffNN (0 : ℚ⟦X⟧) := by intro n; simp

theorem coeffNN_one : CoeffNN (1 : ℚ⟦X⟧) := by
  intro n
  rw [coeff_one]
  split <;> decide

theorem coeffNN_C {c : ℚ} (h : 0 ≤ c) : CoeffNN (C c) := by
  intro n
  cases n <;> simp [h]

theorem coeffNN_X : CoeffNN (X : ℚ⟦X⟧) := by
  intro n
  rw [coeff_X]
  split <;> decide

theorem CoeffNN.pow {p : ℚ⟦X⟧} (hp : CoeffNN p) (n : ℕ) : CoeffNN (p^n) := by
  induction n with
  | zero => simpa using coeffNN_one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

/-- Write 1/(1-c X) without any use of analytic convergence. -/
noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

theorem coeffNN_geom {c : ℚ} (hc : 0 ≤ c) : CoeffNN (geom c) := by
  intro n
  rw [geom,coeff_mk]
  exact pow_nonneg hc n

theorem one_sub_CX_mul_geom (c : ℚ) :
    (1-C c * X)*geom c = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  have hx := coeff_X_pow_mul' (geom c) 1 n
  rw [pow_one] at hx
  rw [map_sub,coeff_C_mul,hx]
  cases n with
  | zero => simp [geom]
  | succ n => simp [geom,coeff_one,pow_succ,mul_comm]

def rho : ℚ := 11/20
noncomputable def smoothing : ℚ⟦X⟧ := geom (1/rho)

def SmoothNN (p : ℚ⟦X⟧) : Prop := CoeffNN (p*smoothing)

theorem CoeffNN.smooth {p : ℚ⟦X⟧} (hp : CoeffNN p) : SmoothNN p :=
  hp.mul (coeffNN_geom (by norm_num [rho]))

theorem SmoothNN.add {p q : ℚ⟦X⟧} (hp : SmoothNN p) (hq : SmoothNN q) : SmoothNN (p+q) := by
  unfold SmoothNN at *
  rw [add_mul]
  exact hp.add hq

theorem SmoothNN.mul_coeffNN {p q : ℚ⟦X⟧} (hp : SmoothNN p) (hq : CoeffNN q) :
    SmoothNN (p*q) := by
  unfold SmoothNN at *
  rw [mul_right_comm]
  exact hp.mul hq

theorem CoeffNN.mul_smooth {p q : ℚ⟦X⟧} (hp : CoeffNN p) (hq : SmoothNN q) :
    SmoothNN (p*q) := by rw [mul_comm]; exact hq.mul_coeffNN hp

theorem smoothNN_one_sub_CX {c : ℚ} (hc : c ≤ 1/rho) : SmoothNN (1-C c * X) := by
  have H : (1-C c * X : ℚ⟦X⟧) =
      (1-C (1/rho)*X) + C (1/rho-c)*X := by rw [map_sub]; ring
  unfold SmoothNN
  rw [H,add_mul,smoothing,one_sub_CX_mul_geom]
  exact coeffNN_one.add (((coeffNN_C (sub_nonneg.mpr hc)).mul coeffNN_X).mul
    (coeffNN_geom (by norm_num [rho])))

theorem smoothNN_rho_sub_X : SmoothNN (C rho - X) := by
  have Hr : C rho - X = (C rho : ℚ⟦X⟧) * (1-C (1/rho)*X) := by
    rw [mul_sub,mul_one,← mul_assoc,← map_mul]
    norm_num [rho]
  rw [Hr]
  exact (coeffNN_C (by norm_num [rho])).mul_smooth (smoothNN_one_sub_CX le_rfl)

noncomputable def derivative : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ :=
  MvPowerSeries.pderiv ()

@[simp] theorem derivative_X : derivative (X : ℚ⟦X⟧) = 1 :=
  MvPowerSeries.pderiv_X_self

noncomputable def differentialPoly : ℚ⟦X⟧ := 1 + C 3*X - C (1/3)*X^2

/-- E_h is the weighted derivative from the forest inequality of §2. -/
noncomputable def differentialE (h : ℚ) (P : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  differentialPoly * derivative P - C h * P

theorem differentialE_product (h k : ℚ) (P Q : ℚ⟦X⟧) :
    differentialE (h+k) (P*Q) = differentialE h P * Q + P * differentialE k Q := by
  simp only [differentialE,Derivation.leibniz,smul_eq_mul,map_add]
  ring

theorem differentialE_change_index (h k : ℚ) (P : ℚ⟦X⟧) :
    differentialE (h+k) P = differentialE h P - C k * P := by
  rw [differentialE,differentialE,map_add]
  ring

theorem differentialE_add (h : ℚ) (P Q : ℚ⟦X⟧) :
    differentialE h (P+Q) = differentialE h P + differentialE h Q := by
  simp only [differentialE,map_add]
  ring

theorem derivative_geom_one :
    derivative (geom 1) = geom 1 ^ 2 := by
  have H := congrArg (⇑derivative) (one_sub_CX_mul_geom 1)
  simp only [map_one,one_mul,Derivation.leibniz,smul_eq_mul,map_sub,Derivation.map_one_eq_zero,
    derivative_X,zero_sub] at H
  have G : (1-X : ℚ⟦X⟧)*geom 1 = 1 := by simpa using one_sub_CX_mul_geom 1
  have D := congrArg (fun p => geom 1 * p) H
  have H' : (geom 1 : ℚ⟦X⟧) * ((1-X)*derivative (geom 1) + geom 1 * (-1)) =
      derivative (geom 1) - geom 1 ^ 2 := by
    rw [mul_add,← mul_assoc,mul_comm (geom 1) (1-X),G,one_mul]
    ring
  rw [H',mul_zero] at D
  exact sub_eq_zero.mp D

theorem differentialE_geom_one :
    differentialE 1 (geom 1) = (C 4 - C (1/3)*X)*X*(geom 1)^2 := by
  rw [differentialE,derivative_geom_one,map_one,one_mul]
  have h : (1-X : ℚ⟦X⟧)*geom 1 = 1 := by simpa using one_sub_CX_mul_geom 1
  have h' : (1-X : ℚ⟦X⟧)*geom 1^2 = geom 1 := by
    rw [pow_two,← mul_assoc,h,one_mul]
  calc
    _ = differentialPoly * geom 1^2 - (1-X)*geom 1^2 :=
      congrArg (fun q => differentialPoly * geom 1^2 - q) h'.symm
    _ = _ := by
      rw [differentialPoly,show (4 : ℚ) = 3+1 by norm_num,map_add,map_one]
      ring

/-- Lowering the normalization by one preserves the differential inequality
provided the underlying series has nonnegative coefficients. -/
theorem admissible_lower_parameter (h : ℚ) (P : ℚ⟦X⟧)
    (hp : CoeffNN P) (hE : SmoothNN (differentialE h P)) :
    SmoothNN (differentialE (h+1) (P * geom 1)) := by
  rw [differentialE_product,differentialE_geom_one]
  refine (hE.mul_coeffNN (coeffNN_geom (by decide))).add (hp.mul_smooth ?_)
  have H := (smoothNN_one_sub_CX (c := 1/12) (by norm_num [rho])).mul_coeffNN
    ((coeffNN_C (c := 4) (by decide)).mul (coeffNN_X.mul ((coeffNN_geom (c := 1) (by decide)).pow 2)))
  have H' : (1-C (1/12) * X : ℚ⟦X⟧) * (C 4 * (X * (geom 1)^2)) =
        (C 4 - C (1/3)*X)*X*(geom 1)^2 := by
    have hh : (C (1/12) : ℚ⟦X⟧)*C 4 = C (1/3) := by rw [← map_mul]; norm_num
    calc
      _ = (C 4 - (C (1/12)*C 4)*X)*X*(geom 1)^2 := by ring
      _ = _ := by rw [hh]
  exact H' ▸ H

#print axioms differentialE_product
#print axioms admissible_lower_parameter

end HTTrees.ForestAnalytic
