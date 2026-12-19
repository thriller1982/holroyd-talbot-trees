module

public import HTTrees.PrefixMomentHighTest
public import HTTrees.MiddleMomentAlgebra
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

def prefixAdjustment (strong : Bool) (a s i j : ℚ) : ℚ :=
  (if strong then 620/1000 else -(20/1000)+205/1000*a-58/1000*s)+23/100*j-31/100*i

private noncomputable def prefixPolyX : ℚ[X] := Polynomial.X*(1-Polynomial.X)
private noncomputable def prefixPolyL : ℚ[X] :=
  1+Polynomial.C 3*Polynomial.X-Polynomial.C (1/3)*Polynomial.X^2
private noncomputable def prefixPolyL' : ℚ[X] :=
  Polynomial.C 3-Polynomial.C (2/3)*Polynomial.X
private noncomputable def prefixPolyCubic (W : ℕ → ℚ) : ℚ[X] :=
  Polynomial.C (W 0)+Polynomial.C (W 1)*Polynomial.X+
    Polynomial.C (W 2)*Polynomial.X^2+Polynomial.C (W 3)*Polynomial.X^3

private theorem coe_prefixPolyCubic (W : ℕ → ℚ) : (prefixPolyCubic W : ℚ⟦X⟧) = momentCubic W := by
  simp [prefixPolyCubic,momentCubic]

theorem prefixY_series (strong : Bool) (a s i j : ℚ) :
    momentCubic (prefixY strong a s i j) =
      C (prefixAdjustment strong a s i j)+C (24636/100000)*
        ((C i-C (i+j+a)*X)*differentialPoly+C s*momentX+momentX*derivative differentialPoly) := by
  have H : prefixPolyCubic (prefixY strong a s i j) =
      Polynomial.C (prefixAdjustment strong a s i j)+Polynomial.C (24636/100000)*
        ((Polynomial.C i-Polynomial.C (i+j+a)*Polynomial.X)*prefixPolyL+
          Polynomial.C s*prefixPolyX+prefixPolyX*prefixPolyL') := by
    apply Polynomial.funext
    intro t
    cases strong <;>
      norm_num [prefixPolyCubic,prefixY,prefixAdjustment,prefixPolyL,prefixPolyX,prefixPolyL'] <;> ring
  rw [forest_derivative_L]
  simpa [coe_prefixPolyCubic,prefixPolyL,prefixPolyL',prefixPolyX,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) H

/-- Turn binomial tests (III) into the unsimplified conditional
success bound, retaining the exact penalty constant. -/
theorem prefix_phi_cap_from_tests {k a i j : ℕ} {s : ℚ} (strong : Bool)
    (hk : 100 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)+s) H))
    (hTest : ∀ K ≤ k-i, 0 ≤ phi K (K+(k-a-j))
      (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY strong a s i j l))) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment strong a s i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  let ℓ := k-i
  let M := 2*k-a-i-j
  let W := momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY strong a s i j l)
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0<k by omega)
  have hM : ℓ+1 ≤ M := by dsimp [ℓ,M]; omega
  have hSlope : (((ℓ-1 : ℕ) : ℚ)) ≤ rho*((M-2 : ℕ) : ℚ) := by
    have H₀ : ℓ-1 ≤ k-1 := Nat.sub_le_sub_right (Nat.sub_le _ _) _
    have H₁ : 2*k-13 ≤ M-2 := by dsimp [M]; omega
    have H₀' : ((ℓ-1 : ℕ) : ℚ) ≤ ((k-1 : ℕ) : ℚ) := by exact_mod_cast H₀
    have H₁' : ((2*k-13 : ℕ) : ℚ) ≤ ((M-2 : ℕ) : ℚ) := by exact_mod_cast H₁
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at H₀'
    rw [Nat.cast_sub (show 13 ≤ 2*k by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at H₁'
    have Hk : (100 : ℚ) ≤ k := by exact_mod_cast hk
    norm_num [rho]
    linarith
  have hWeighted : 0 ≤ phi ℓ M (H*W) := by
    rw [phi_mixture (by omega : ℓ ≤ M)]
    apply Finset.sum_nonneg
    intro t ht
    refine mul_nonneg (hH t) ?_
    have Ht := Finset.mem_range.mp ht
    have hEq : M-t = (ℓ-t)+(k-a-j) := by dsimp [M,ℓ] at *; omega
    rw [hEq]
    exact hTest (ℓ-t) (Nat.sub_le _ _)
  let b : ℚ := 24636/100000
  let c := prefixAdjustment strong a s i j
  let Q := ((C (2*(k : ℚ)+s)*momentX-(C (ℓ : ℚ)-C (M : ℚ)*X)*differentialPoly)*C b+
    momentX*derivative (differentialPoly*C b))
  have hDual : phi ℓ M (Q*H) ≤ 0 :=
    phi_differential_dual hM hSlope hE (coeffNN_C (by norm_num [b]))
  have hℓ : (ℓ : ℚ) = (k : ℚ)-i := by dsimp [ℓ]; rw [Nat.cast_sub (by omega)]
  have hM' : (M : ℚ) = 2*(k : ℚ)-a-i-j := by
    dsimp [M]
    push_cast [Nat.cast_sub (by omega : j ≤ 2*k-a-i),
      Nat.cast_sub (by omega : i ≤ 2*k-a),Nat.cast_sub (by omega : a ≤ 2*k)]
    rfl
  have hW : W = C (k : ℚ)*(C (38766/100000)-X)+C c+Q := by
    dsimp only [W,Q,c,b]
    rw [momentCubic_affine,firstMoment_f_series,prefixY_series,hℓ,hM']
    simp only [map_sub,map_add,map_mul,Derivation.leibniz,smul_eq_mul,forest_derivative_C,
      mul_zero,zero_add,momentA]
    have H : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := by
      rw [show (2 : ℚ)=1+1 by norm_num,map_add,map_one]
      norm_num
    rw [H]
    ring
  rw [hW,mul_add,mul_add,phi_add,phi_add,mul_comm H Q] at hWeighted
  have hPos : 0 ≤ phi ℓ M ((C (k : ℚ)*(C (38766/100000)-X)+C c)*H) := by
    rw [add_mul,phi_add,mul_comm (C (k : ℚ)*(C (38766/100000)-X)) H,mul_comm (C c) H]
    linarith
  rw [add_mul,phi_add,mul_assoc,phi_C_mul,sub_mul,phi_sub,phi_C_mul,phi_C_mul] at hPos
  change phi ℓ M (X*H) ≤ (38766/100000+c/(k : ℚ))*phi ℓ M H
  by_contra! hbad
  have Hb := mul_lt_mul_of_pos_left hbad hk'
  have Hc : (k : ℚ)*((38766/100000+c/(k : ℚ))*phi ℓ M H) =
      (k : ℚ)*((38766/100000)*phi ℓ M H)+c*phi ℓ M H := by field_simp
  rw [Hc] at Hb
  nlinarith only [hPos,Hb]

theorem prefix_phi_cap_rank_ge_171 {k a i j : ℕ} {s : ℚ}
    (hk : 171 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9) (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)+s) H)) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment false a s i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  apply prefix_phi_cap_from_tests false (by omega : 100 ≤ k) ha hij hH hE
  intro K hK
  apply prefix_phi_high_nonneg (by omega : 160 ≤ K+(k-a-j)) _ _ (by positivity)
    (by exact_mod_cast ha) hs0 hs6 (by positivity) (by positivity) (by exact_mod_cast hij)
  · push_cast [Nat.cast_sub (by omega : j ≤ k-a),Nat.cast_sub (by omega : a ≤ k)]
    ring
  · have Hpos : 0 < ((K+(k-a-j) : ℕ) : ℚ) := by exact_mod_cast (show 0 < K+(k-a-j) by omega)
    rw [div_le_iff₀ Hpos]
    have Hbound : 9*K ≤ 11*(k-a-j) := by omega
    have H' : (9 : ℚ)*K ≤ 11*((k-a-j : ℕ) : ℚ) := by exact_mod_cast Hbound
    rw [Nat.cast_add]
    linarith

#print axioms prefix_phi_cap_from_tests
#print axioms prefix_phi_cap_rank_ge_171

end HTTrees.ForestAnalytic
