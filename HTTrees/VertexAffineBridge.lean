module

public import HTTrees.PolynomialMomentCertificate
public import HTTrees.TemplateTailMonotonicity
public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

theorem vertexAffine_phi_imp {K B r m : ℕ} {f Y : ℕ → ℚ} {g : ℚ⟦X⟧}
    {lam C0 c : ℚ} (hB : 0<B) (hr : 0<r)
    (hid : momentPolynomial m (fun i => (r : ℚ)*f i+Y i)=
      C (r : ℚ)*(C lam*X+C C0-g)+C c)
    (H : 0≤phi K (K+B) (momentPolynomial m (fun i => (r : ℚ)*f i+Y i))) :
    phi K (K+B) g ≤ (lam*((K : ℚ)/((K+B : ℕ) : ℚ))+C0+c/(r : ℚ))*phi K (K+B) 1 := by
  rw [hid,phi_add,phi_C_mul,phi_sub,phi_add,phi_C_mul,show C C0=C C0*1 by simp,
    phi_C_mul,show C c=C c*1 by simp,phi_C_mul] at H
  have Hx : phi K (K+B) X = ((K : ℚ)/((K+B : ℕ) : ℚ))*phi K (K+B) 1 := by
    by_cases h : K=0
    · subst K; simp [phi]
    · have HE := chooseMoment_succ_mul (n:=K+B) (K:=K) (j:=0) (by omega)
      simp only [Nat.sub_zero,chooseMoment_zero] at HE
      rw [show (X : ℚ⟦X⟧)=X^1 by simp,phi_monomial (Nat.le_add_right K B),
        ← chooseMoment,phi_one]
      apply (mul_left_injective₀ (b:=((K+B : ℕ) : ℚ)) (by positivity))
      field_simp
      linarith only [HE]
  rw [Hx] at H
  have hrp : (0 : ℚ)<r := by positivity
  apply (mul_le_mul_iff_right₀ hrp).mp
  have Hc : (c/(r : ℚ))*(r : ℚ)=c := by field_simp
  calc
    _ ≤ ((r : ℚ)*(lam*((K : ℚ)/((K+B : ℕ) : ℚ))+C0)+c)*phi K (K+B) 1 := by
      linear_combination H
    _ = _ := by linear_combination -(phi K (K+B) 1)*Hc

def vertexAffineError (r : ℕ) : ℚ := if r<9 then 49/100 else 35/100

def vertexAffineY (r : ℕ) (i : ℕ) : ℚ := if i=0 then vertexAffineError r else 0

def vertexAffineChooseMoment (n K i : ℕ) : ℚ :=
  if i≤K then (transitionFastChoose (n-i) (K-i) : ℚ) else 0

@[simp] theorem vertexAffineChooseMoment_eq (n K i : ℕ) :
    vertexAffineChooseMoment n K i = chooseMoment n K i := by
  simp [vertexAffineChooseMoment,chooseMoment]

def vertexAffineSmallCheck (m j : ℕ) (f : ℕ → ℚ) : Bool :=
  (List.range 33).all fun r => (List.range 32).all fun K =>
    let B := r-1+j
    if 5≤r ∧ K<r ∧ K+B<32 ∧ (m≠10 ∨ K<B) then
      decide (0≤∑ i ∈ Finset.range (m+1),
        ((r : ℚ)*f i+vertexAffineY r i)*vertexAffineChooseMoment (K+B) K i)
    else true

theorem vertexAffineSmall_of_check {m j r K : ℕ} {f : ℕ → ℚ}
    (H : vertexAffineSmallCheck m j f = true)
    (hr : 5≤r) (hK : K<r) (hN : K+(r-1+j)<32)
    (hskip : m≠10 ∨ K<r-1+j) :
    0≤phi K (K+(r-1+j)) (momentPolynomial m (fun i => (r : ℚ)*f i+vertexAffineY r i)) := by
  have hr' : r<33 := by omega
  unfold vertexAffineSmallCheck at H
  have H := (List.all_eq_true.mp H) r (List.mem_range.mpr hr')
  have H := (List.all_eq_true.mp H) K (List.mem_range.mpr (by omega))
  rw [if_pos ⟨hr,hK,hN,hskip⟩] at H
  rw [phi_momentPolynomial (Nat.le_add_right K _)]
  have HH := of_decide_eq_true H
  simpa only [vertexAffineChooseMoment_eq] using HH

theorem vertexAffineHigh_of_cert {m j r K : ℕ} {f Y : ℕ → ℚ} (hj : j≤1) (hm : m≤32)
    (H : ∀ p : ℚ, 0≤p → p≤1/2 → ∀ n : ℕ, 32≤n →
      0≤(clearedMomentPoly m f Y ((1 : ℚ)-j) p).eval (n : ℚ))
    (hK : K<r) (hN : 32≤K+(r-1+j))
    (hY : Y = fun i => if i=0 then 35/100 else 0) :
    0≤phi K (K+(r-1+j)) (momentPolynomial m (fun i => (r : ℚ)*f i+vertexAffineY r i)) := by
  let B := r-1+j
  have hr : 9≤r := by omega
  have HY : vertexAffineY r = Y := by rw [hY]; ext i; simp [vertexAffineY,vertexAffineError,not_lt_of_ge hr]
  rw [HY]
  have hb : (B : ℚ)+(1-(j : ℚ))=r := by
    dsimp [B]
    push_cast [Nat.cast_sub (show 1≤r by omega)]
    ring
  have hp0 : 0≤(K : ℚ)/((K+B : ℕ) : ℚ) := by positivity
  have hpos : (0 : ℚ)<((K+B : ℕ) : ℚ) := by exact_mod_cast (show 0<K+B by omega)
  have hp1 : (K : ℚ)/((K+B : ℕ) : ℚ)≤1/2 := by
    apply (div_le_iff₀ hpos).mpr
    have Hkb : (K : ℚ)≤B := by exact_mod_cast (show K≤B by dsimp [B]; omega)
    push_cast
    linarith
  exact phi_momentPolynomial_nonneg_of_cert (hm.trans hN) (by omega) hb
    (H _ hp0 hp1 _ hN)

#print axioms vertexAffine_phi_imp
#print axioms vertexAffineSmall_of_check
#print axioms vertexAffineHigh_of_cert

end HTTrees.ForestAnalytic
