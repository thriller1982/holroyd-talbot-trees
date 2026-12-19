module

public import HTTrees.C1DifferentialScalar
public import HTTrees.SliceMomentVariance
public import HTTrees.ForestMomentSmoothing
public import HTTrees.WeightedProjection

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def sliceFirstWeight (k B i : ℕ) : ℚ := ((k-i : ℕ) : ℚ)/((k-i+B : ℕ) : ℚ)

noncomputable def sliceBinomWeight (H : ℚ⟦X⟧) (k B i : ℕ) : ℚ :=
  coeff i H * ((k-i+B).choose (k-i) : ℚ)

theorem sliceFirstWeight_antitone {k B : ℕ} (hB : 0<B) :
    Antitone (sliceFirstWeight k B) := by
  intro i j hij
  unfold sliceFirstWeight
  have h : ((k-j : ℕ) : ℚ)≤((k-i : ℕ) : ℚ) := by exact_mod_cast Nat.sub_le_sub_left hij k
  have hB' : (0 : ℚ)<B := by exact_mod_cast hB
  have E := mul_le_mul_of_nonneg_right h hB'.le
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [E]

theorem phi_slice_weight_sum (H : ℚ⟦X⟧) (k B : ℕ) :
    phi k (k+B) H=∑ i ∈ Finset.range (k+1),sliceBinomWeight H k B i := by
  unfold phi
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [sliceBinomWeight,show k+B-i=k-i+B by omega]

theorem phi_slice_first_sum (H : ℚ⟦X⟧) (k B : ℕ) (hB : 2≤B) :
    phi k (k+B) (X*H)=∑ i ∈ Finset.range (k+1),sliceBinomWeight H k B i*sliceFirstWeight k B i := by
  rw [mul_comm X H,phi_mixture (by omega : k≤k+B)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show k+B-i=k-i+B by omega]
  have E := (chooseMoments_two_normalized (K:=k-i) (B:=B) hB).1
  have J : phi (k-i) (k-i+B) X=chooseMoment (k-i+B) (k-i) 1 := by
    conv_lhs => rw [← pow_one X,phi_monomial (by omega : k-i≤k-i+B)]
    rfl
  rw [J,E,chooseMoment_zero,sliceBinomWeight,sliceFirstWeight]
  ring

theorem phi_slice_first_le_half {H : ℚ⟦X⟧} (hH : CoeffNN H) {k B : ℕ}
    (hk : k≤B) (hB : 2≤B) :
    2*phi k (k+B) (X*H)≤phi k (k+B) H := by
  rw [phi_slice_first_sum H k B hB,phi_slice_weight_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h : ((k-i : ℕ) : ℚ)≤B := by exact_mod_cast (show k-i≤B by omega)
  have hπ : 2*sliceFirstWeight k B i≤1 := by
    unfold sliceFirstWeight
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  have E := mul_le_mul_of_nonneg_left hπ (show 0≤sliceBinomWeight H k B i from
    mul_nonneg (hH i) (by positivity))
  linarith only [E]

private theorem slice_weight_covariance {H : ℚ⟦X⟧} (hH : CoeffNN H) {k B : ℕ} (hB : 2≤B) :
    phi k (k+B) H*phi k (k+B) (X*(X*derivative H)) ≤
      phi k (k+B) (X*derivative H)*phi k (k+B) (X*H) := by
  rw [phi_slice_first_sum _ k B hB,phi_slice_first_sum H k B hB,phi_slice_weight_sum H,
    phi_slice_weight_sum (X*derivative H)]
  have E (i : ℕ) : sliceBinomWeight (X*derivative H) k B i=sliceBinomWeight H k B i*(i : ℚ) := by
    rw [sliceBinomWeight,sliceBinomWeight,coeff_X_mul_forest_derivative]
    ring
  simp only [E]
  exact weighted_antitone_sum (Finset.range (k+1)) (sliceBinomWeight H k B) (fun i => (i : ℚ))
    (sliceFirstWeight k B) (fun i _ => mul_nonneg (hH i) (by positivity))
    (fun i j h => by change (i : ℚ)≤(j : ℚ); exact_mod_cast h) (sliceFirstWeight_antitone (by omega))

theorem c1Moment_differential {H : ℚ⟦X⟧} (hH : CoeffNN H)
    {k B : ℕ} (hk : 2≤k) (hkB : k≤B) {D : ℚ} (hE : SmoothNN (differentialE D H))
    (hA : 0<phi k (k+B) H) :
    let y := phi k (k+B) (X*H)/phi k (k+B) H
    (k+B : ℕ)*y+D*c1MomentGain (1/(4*((k : ℚ)-1))) y≤k := by
  let T := X*derivative H
  have hT : CoeffNN T := by
    intro i
    change 0≤coeff i (X*derivative H)
    rw [coeff_X_mul_forest_derivative]
    exact mul_nonneg (hH i) (by positivity)
  have h2B : 2≤B := by omega
  have hkq : (2 : ℚ)≤k := by exact_mod_cast hk
  have hkBq : (k : ℚ)≤B := by exact_mod_cast hkB
  have εpos : 0≤1/(4*((k : ℚ)-1)) := div_nonneg (by norm_num) (by linarith)
  have δle : (4/27)/((B : ℚ)-1)≤1/(4*((k : ℚ)-1)) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have J := phi_slice_two_moment hT (k:=k) (B:=B) h2B
  have U (f : ℚ⟦X⟧) (hf : CoeffNN f) : 0≤phi k (k+B) (f*T) := phi_nonneg _ _ (hf.mul hT)
  have E := phi_euler (k:=k) (M:=k+B) (by omega) H
  rw [show (X*(1-X))*derivative H=T-X*T by dsimp [T]; ring,phi_sub] at E
  have L : 0≤phi k (k+B) (X*differentialE D H) := by
    have H₀ := phi_smooth_nonneg (k:=k-1) (M:=k+B-1) (by omega) (by
      push_cast [Nat.cast_sub (show 1≤k by omega),Nat.cast_sub (show 1≤k+B by omega)]
      norm_num [rho]
      linarith) hE
    have R := phi_X_mul (k-1) (k+B-1) (differentialE D H)
    rw [show k-1+1=k by omega,show k+B-1+1=k+B by omega] at R
    rwa [R]
  have D₀ : X*differentialE D H=T+C 3*(X*T)-C (1/3)*(X^2*T)-C D*(X*H) := by
    dsimp [differentialE,differentialPoly,T]
    ring
  rw [D₀,phi_sub,phi_sub,phi_add,phi_C_mul,phi_C_mul,phi_C_mul] at L
  dsimp only
  refine c1Moment_combine_raw hA (phi_nonneg _ _ (coeffNN_X.mul hH)) (phi_slice_first_le_half hH hkB h2B)
    (phi_nonneg _ _ hT) (U X coeffNN_X) (slice_weight_covariance hH h2B) (U (X^2) (coeffNN_X.pow 2)) εpos ?_ ?_ ?_
  · exact J.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right δle (phi_nonneg _ _ hT))) (phi_nonneg _ _ hT))
  · linarith only [E]
  · linarith only [L]

#print axioms c1Moment_differential

end HTTrees.ForestAnalytic
