module

public import HTTrees.ForestMomentSmoothing
public import HTTrees.ForestE3

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def momentX : ℚ⟦X⟧ := X*(1-X)

/-- The coefficient-dual identity before imposing its sign. -/
theorem phi_differential_identity {k M : ℕ} (hKM : k ≤ M)
    (h : ℚ) (H Ψ : ℚ⟦X⟧) :
    phi k M (((C h*momentX-(C (k : ℚ)-C (M : ℚ)*X)*differentialPoly)*Ψ +
      momentX*derivative (differentialPoly*Ψ))*H) +
    phi k M (momentX*Ψ*differentialE h H) = 0 := by
  rw [← phi_add]
  set P := differentialPoly*Ψ*H
  have he : (((C h*momentX-(C (k : ℚ)-C (M : ℚ)*X)*differentialPoly)*Ψ +
      momentX*derivative (differentialPoly*Ψ))*H) + momentX*Ψ*differentialE h H =
      momentX*derivative P - ((C (k : ℚ)-C (M : ℚ)*X)*P) := by
    simp only [P,differentialE,Derivation.leibniz,smul_eq_mul]
    ring
  rw [he,sub_mul,phi_sub,phi_sub,mul_assoc,phi_C_mul,phi_C_mul]
  have H := phi_euler hKM P
  change phi k M (momentX*derivative P) = _ at H
  linarith

/-- The signed coefficient rule of Section 2; positive multiplier
series can be used, in particular b or b·t with b≥0. -/
theorem phi_differential_dual {k M : ℕ} (hKM : k+1 ≤ M)
    (hSlope : ((k-1 : ℕ) : ℚ) ≤ rho*((M-2 : ℕ) : ℚ))
    {h : ℚ} {H Ψ : ℚ⟦X⟧} (hH : SmoothNN (differentialE h H)) (hΨ : CoeffNN Ψ) :
    phi k M (((C h*momentX-(C (k : ℚ)-C (M : ℚ)*X)*differentialPoly)*Ψ +
      momentX*derivative (differentialPoly*Ψ))*H) ≤ 0 := by
  have HE := phi_differential_identity (show k ≤ M by omega) h H Ψ
  have hL : 0 ≤ phi k M (momentX*Ψ*differentialE h H) := by
    rw [mul_assoc]
    exact phi_smoothed_shift_nonneg hKM hSlope (hΨ.mul_smooth hH)
  linarith

/-- Forest-specific instance with the admissible normalization and
the degree bound needed by the middle-rank estimates. -/
theorem forest_phi_middle_rank {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (D : Finset V) {r k : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card)
    (hk : k ≤ r) (hk0 : 1 ≤ k)
    {Ψ : ℚ⟦X⟧} (hΨ : CoeffNN Ψ) :
    let H := forestH G D (2*r)
    phi k (2*k) (((C (2*k : ℚ)*momentX-(C (k : ℚ)-C (2*k : ℚ)*X)*differentialPoly)*Ψ +
      momentX*derivative (differentialPoly*Ψ))*H) ≤ 0 := by
  let H := forestH G D (2*r)
  have H' : SmoothNN (differentialE ((D.card : ℚ)-((2*r : ℤ) : ℚ)) H) :=
    forest_differential hG D hm
  have Hn : CoeffNN H := coeffNN_forestH hG hm
  have Hd : (2*k : ℚ) ≤ (D.card : ℚ)-((2*r : ℤ) : ℚ) := by
    have H₁ : (4 : ℚ)*(r : ℚ) ≤ D.card := by exact_mod_cast hD
    have H₂ : (k : ℚ) ≤ r := by exact_mod_cast hk
    push_cast
    linarith
  have Hlower : SmoothNN (differentialE (2*k : ℚ) H) := by
    have he : differentialE (2*k : ℚ) H =
        differentialE ((D.card : ℚ)-((2*r : ℤ) : ℚ)) H +
          C ((D.card : ℚ)-((2*r : ℤ) : ℚ)-(2*k : ℚ))*H := by
      simp only [differentialE,map_sub]
      ring
    rw [he]
    exact H'.add (((coeffNN_C (sub_nonneg.mpr Hd)).mul Hn).smooth)
  have hSlope : (((k-1 : ℕ) : ℚ)) ≤ rho*((2*k-2 : ℕ) : ℚ) := by
    rw [show 2*k-2=2*(k-1) by omega,Nat.cast_mul]
    norm_num [rho]
    have Hn : (0 : ℚ) ≤ (↑(k-1) : ℚ) := by exact_mod_cast Nat.zero_le _
    linarith
  have Hp := phi_differential_dual (k:=k) (M:=2*k) (by omega) hSlope Hlower hΨ
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using Hp

#print axioms phi_differential_dual
#print axioms forest_phi_middle_rank

end HTTrees.ForestAnalytic
