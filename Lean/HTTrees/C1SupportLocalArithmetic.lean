module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem c1_support_local_mono {A B t E x d : ℚ}
    (hB : 0≤B) (h₁ : 0≤A+B) (h₂ : 0≤A-B*E) (h : d≤x) :
    A*d+B*max d (t-E*d)≤A*x+B*max x (t-E*x) := by
  have K (s : ℚ) : A*s+B*max s (t-E*s)=max ((A+B)*s) ((A-B*E)*s+B*t) := by
    rw [mul_max_of_nonneg _ _ hB,add_max]
    congr 1 <;> ring
  rw [K d,K x]
  exact max_le_max (mul_le_mul_of_nonneg_left h h₁)
    (add_le_add (mul_le_mul_of_nonneg_left h h₂) le_rfl)

theorem c1_support_local_replace {d Δ σ e t H E B U : ℚ}
    (hH : 0<H) (hB : 0≤B) (hDE : Δ≤d) (hd : d≤H*σ) (he : e≤E*d)
    (hM : 0≤1+1/H-B*E)
    (hUnion : σ+d+B*max d (t-e)+U≤1) :
    (1+1/H)*Δ+B*max Δ (t-E*Δ)+U≤1 := by
  have P : d/H≤σ := (div_le_iff₀ hH).mpr (by simpa only [mul_comm] using hd)
  have L := c1_support_local_mono (A:=1+1/H) (B:=B) (t:=t) (E:=E) hB (by positivity) hM hDE
  have F := mul_le_mul_of_nonneg_left (max_le_max (le_rfl : d≤d) (sub_le_sub_left he t)) hB
  have E' : (1+1/H)*d=d+d/H := by rw [add_mul,one_mul,one_div,mul_comm H⁻¹,← div_eq_mul_inv]
  rw [E'] at L
  linarith only [L,P,F,hUnion]

#print axioms c1_support_local_replace

end HTTrees.ForestAnalytic
