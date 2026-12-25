module

public import HTTrees.PrefixMomentBound
public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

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

def prefixBudget (alt : Bool) : ℚ := if alt then 265/1000 else 24636/100000

def prefixFWithBudget (b : ℚ) : ℕ → ℚ
  | 0 => 38766/100000-b
  | 1 => b-1
  | 2 => 13*b/3
  | 3 => -2*b/3
  | _ => 0

def prefixYWithBudget (b : ℚ) (strong : Bool) (a s i j : ℚ) : ℕ → ℚ
  | 0 => prefixAdjustment strong a s i j + b*i
  | 1 => b*(3*i-(i+j+a)+s+3)
  | 2 => b*(-i/3-3*(i+j+a)-s-11/3)
  | 3 => b*((i+j+a)/3+2/3)
  | _ => 0

theorem prefixFWithBudget_standard (l : ℕ) :
    prefixFWithBudget (prefixBudget false) l = firstMoment_f l := by
  match l with
  | 0 | 1 | 2 | 3 => norm_num [prefixBudget,prefixFWithBudget,firstMoment_f]
  | l+4 => rfl

theorem prefixYWithBudget_standard (strong : Bool) (a s i j : ℚ) (l : ℕ) :
    prefixYWithBudget (prefixBudget false) strong a s i j l = prefixY strong a s i j l := by
  cases strong <;>
  match l with
  | 0 | 1 | 2 | 3 => norm_num [prefixBudget,prefixYWithBudget,prefixAdjustment,prefixY] <;> ring
  | l+4 => rfl

theorem prefixFInt_eq_scaled (alt : Bool) (l : ℕ) :
    (prefixFInt alt l : ℚ) = 300000*prefixFWithBudget (prefixBudget alt) l := by
  cases alt <;>
  match l with
  | 0 | 1 | 2 | 3 => norm_num [prefixFInt,prefixBInt,prefixBThirdInt,prefixBudget,prefixFWithBudget]
  | l+4 => simp [prefixFInt,prefixFWithBudget]

theorem prefixYInt_eq_scaled (alt strong : Bool) (a s i j : ℤ) (l : ℕ) :
    (prefixYInt alt strong a s i j l : ℚ) =
      300000*prefixYWithBudget (prefixBudget alt) strong a s i j l := by
  cases alt <;> cases strong <;>
  match l with
  | 0 | 1 | 2 | 3 =>
    norm_num [prefixYInt,prefixBInt,prefixBThirdInt,prefixBudget,prefixYWithBudget,prefixAdjustment] <;> ring
  | l+4 => simp [prefixYInt,prefixYWithBudget]

@[simp] private theorem prefix_coe_poly_two : ((2 : ℚ[X]) : ℚ⟦X⟧) = 2 := by
  rw [show (2 : ℚ[X])=1+1 by norm_num,Polynomial.coe_add,Polynomial.coe_one]
  norm_num

theorem prefixFWithBudget_series (b : ℚ) :
    momentCubic (prefixFWithBudget b) = C (38766/100000)-X+C b*momentA := by
  have H : prefixPolyCubic (prefixFWithBudget b) =
      Polynomial.C (38766/100000)-Polynomial.X+Polynomial.C b*
        (2*prefixPolyX-(1-2*Polynomial.X)*prefixPolyL) := by
    apply Polynomial.funext
    intro l
    norm_num [prefixPolyCubic,prefixFWithBudget,prefixPolyX,prefixPolyL]
    ring
  simpa [coe_prefixPolyCubic,prefixPolyL,prefixPolyX,momentA,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) H

theorem prefixYWithBudget_series (b : ℚ) (strong : Bool) (a s i j : ℚ) :
    momentCubic (prefixYWithBudget b strong a s i j) =
      C (prefixAdjustment strong a s i j)+C b*
        ((C i-C (i+j+a)*X)*differentialPoly+C s*momentX+momentX*derivative differentialPoly) := by
  have H : prefixPolyCubic (prefixYWithBudget b strong a s i j) =
      Polynomial.C (prefixAdjustment strong a s i j)+Polynomial.C b*
        ((Polynomial.C i-Polynomial.C (i+j+a)*Polynomial.X)*prefixPolyL+
          Polynomial.C s*prefixPolyX+prefixPolyX*prefixPolyL') := by
    apply Polynomial.funext
    intro t
    cases strong <;>
      norm_num [prefixPolyCubic,prefixYWithBudget,prefixAdjustment,prefixPolyL,prefixPolyX,prefixPolyL'] <;> ring
  rw [forest_derivative_L]
  simpa [coe_prefixPolyCubic,prefixPolyL,prefixPolyL',prefixPolyX,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) H

/-- Turn binomial tests (III) into the unsimplified conditional
success bound, retaining the exact penalty constant. -/
theorem prefix_phi_cap_from_tests_with_budget {k a i j : ℕ} {s : ℚ} (strong : Bool)
    (b : ℚ) (hb : 0 ≤ b) (hk : 62 ≤ k ∨ a=0 ∧ 60 ≤ k)
    (ha : a ≤ 2) (hij : i+j ≤ 9)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)+s) H))
    (hTest : ∀ K ≤ k-i, 0 ≤ phi K (K+(k-a-j))
      (momentCubic (fun l => (k : ℚ)*prefixFWithBudget b l+prefixYWithBudget b strong a s i j l))) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment strong a s i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  let ℓ := k-i
  let M := 2*k-a-i-j
  let W := momentCubic (fun l => (k : ℚ)*prefixFWithBudget b l+prefixYWithBudget b strong a s i j l)
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0<k by omega)
  have hM : ℓ+1 ≤ M := by dsimp [ℓ,M]; omega
  have hSlope : (((ℓ-1 : ℕ) : ℚ)) ≤ rho*((M-2 : ℕ) : ℚ) := by
    have H₀ : ℓ-1 ≤ k-1 := Nat.sub_le_sub_right (Nat.sub_le _ _) _
    have H₁ : 2*k-a-11 ≤ M-2 := by dsimp [M]; omega
    have H₀' : ((ℓ-1 : ℕ) : ℚ) ≤ ((k-1 : ℕ) : ℚ) := by exact_mod_cast H₀
    have H₁' : ((2*k-a-11 : ℕ) : ℚ) ≤ ((M-2 : ℕ) : ℚ) := by exact_mod_cast H₁
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at H₀'
    push_cast [Nat.cast_sub (show 11 ≤ 2*k-a by omega),
      Nat.cast_sub (show a ≤ 2*k by omega)] at H₁'
    have Ha : (a : ℚ) ≤ 2 := by exact_mod_cast ha
    norm_num [rho]
    rcases hk with hk | ⟨rfl,hk⟩
    · have Hk : (62 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    · have Hk : (60 : ℚ) ≤ k := by exact_mod_cast hk
      norm_num at H₁'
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
  let c := prefixAdjustment strong a s i j
  let Q := ((C (2*(k : ℚ)+s)*momentX-(C (ℓ : ℚ)-C (M : ℚ)*X)*differentialPoly)*C b+
    momentX*derivative (differentialPoly*C b))
  have hDual : phi ℓ M (Q*H) ≤ 0 :=
    phi_differential_dual hM hSlope hE (coeffNN_C hb)
  have hℓ : (ℓ : ℚ) = (k : ℚ)-i := by dsimp [ℓ]; rw [Nat.cast_sub (by omega)]
  have hM' : (M : ℚ) = 2*(k : ℚ)-a-i-j := by
    dsimp [M]
    push_cast [Nat.cast_sub (by omega : j ≤ 2*k-a-i),
      Nat.cast_sub (by omega : i ≤ 2*k-a),Nat.cast_sub (by omega : a ≤ 2*k)]
    rfl
  have hW : W = C (k : ℚ)*(C (38766/100000)-X)+C c+Q := by
    dsimp only [W,Q,c]
    rw [momentCubic_affine,prefixFWithBudget_series,prefixYWithBudget_series,hℓ,hM']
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


#print axioms prefix_phi_cap_from_tests_with_budget

end HTTrees.ForestAnalytic
