module

public import HTTrees.AlternatingIntervalCover

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

theorem U_step_nonneg {d : ℕ} (hd : d<k)
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    N.U k d≤N.U k (d+1) := by
  apply sub_nonneg.mp
  rw [N.U_step k hd,show alternatingRawWeight^(d+1)*X^2*N.branches =
      X^2*(ForestAnalytic.toZ^(d+1)*(geom (-1))^(d+1)*N.branches) by
        rw [alternatingRawWeight,mul_pow]; ring,
    coeff_X_pow_mul',ite_eq_left (by omega : 2≤k+2)]
  have E := numerator_quota_weight_prefix N.branches (p:=k) (q:=k+2)
    (i:=d+1) (j:=d+1) (by omega) (by omega)
  rw [show k+(k+2)=2*k+2 by omega] at E
  change 0≤coeff k (ForestAnalytic.toZ^(d+1)*(geom (-1))^(d+1)*N.branches)
  rw [← E]
  exact phi_nonneg _ _ hC

theorem V_step_nonneg {d : ℕ} (hd : d<k)
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    N.V k d≤N.V k (d+1) := by
  apply sub_nonneg.mp
  rw [N.V_step k hd,show alternatingRawWeight^d*ForestAnalytic.toZ*X^2*N.branches =
      X^2*(ForestAnalytic.toZ^(d+1)*(geom (-1))^d*N.branches) by
        rw [alternatingRawWeight,mul_pow,pow_succ]; ring,
    coeff_X_pow_mul',ite_eq_left (by omega : 2≤k+2)]
  have E := numerator_quota_weight_prefix N.branches (p:=k) (q:=k+2)
    (i:=d+1) (j:=d) (by omega) (by omega)
  rw [show k+(k+2)=2*k+2 by omega] at E
  change 0≤coeff k (ForestAnalytic.toZ^(d+1)*(geom (-1))^d*N.branches)
  rw [← E]
  exact phi_nonneg _ _ hC

noncomputable def AB (d : ℕ) := N.A k (alternatingCut d 1)+N.B k (alternatingCut d 0)

theorem AB_step_nonneg {d : ℕ} (hd : d<k)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link)) :
    N.AB k d≤N.AB k (d+1) := by
  have E := numeratorAtomicMass_alternating_last_quarter N.link (p:=k) (q:=k+2) (d:=d)
    (by omega) (by omega)
  have E' := numeratorAtomicMass_alternating_first_half N.link (p:=k+1) (q:=k+1) (d:=d)
    (by omega) (by omega)
  have HE : coeff (k+1) (alternatingRawWeight^d*ForestAnalytic.toZ*N.link) -
      coeff k (alternatingRawWeight^d*geom (-1)^2*N.link) =
        coeff (k+1) (ForestAnalytic.toZ^(d+2)*geom (-1)^d*N.link) := by
    rw [← coeff_succ_X_mul k (alternatingRawWeight^d*geom (-1)^2*N.link),← map_sub]
    congr 1
    have H := one_add_X_mul_geom_neg
    rw [add_mul,one_mul] at H
    have HH : X*geom (-1)=1-geom (-1) := eq_sub_of_add_eq' H
    have HX : ForestAnalytic.toZ-X*geom (-1)^2=ForestAnalytic.toZ^2 := by
      calc
        _ = ForestAnalytic.toZ*(1-geom (-1)) := by rw [ForestAnalytic.toZ]; ring
        _ = _ := by rw [← HH,← ForestAnalytic.toZ,pow_two]
    calc
      _ = alternatingRawWeight^d*(ForestAnalytic.toZ-X*geom (-1)^2)*N.link := by ring
      _ = _ := by rw [HX,alternatingRawWeight,mul_pow,pow_add]; ring
  have HQ := numerator_quota_weight_prefix N.link (p:=k+1) (q:=k+1)
    (i:=d+2) (j:=d) (by omega) (by omega)
  rw [show k+1+(k+1)=2*k+2 by omega] at HQ
  rw [← HQ] at HE
  have Hp := phi_nonneg (k+1-(d+2)) ((k+1-(d+2))+(k+1-d)) hB
  change 0≤quotaWeight (numeratorNormalize (2*k+2) N.link) (k+1-(d+2)) (k+1-d) at Hp
  unfold AB A B
  linarith only [E,E',HE,Hp]

end CentralNumerators

theorem choose_le_choose_toward_middle {m a b : ℕ} (h : a≤b) (h' : a+b≤m) :
    m.choose a≤m.choose b := by
  have H (a b : ℕ) (h : a≤b) (h' : b≤m/2) : m.choose a≤m.choose b := by
    induction b with
    | zero =>
      have E : a=0 := by omega
      rw [E]
    | succ b ih =>
      rcases eq_or_lt_of_le h with H|H
      · rw [H]
      · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hb : b≤m/2
  · exact H a b h hb
  · rw [← Nat.choose_symm (show b≤m by omega)]
    exact H a (m-b) (by omega) (by omega)

theorem quotaWeight_balanced_first_two_le_last_two {H : ℚ⟦X⟧} (hH : CoeffNN H)
    {p : ℕ} (hp : 2≤p) :
    quotaWeight H (p-2) p ≤ quotaWeight H p (p-2) := by
  rw [quotaWeight_eq_sum_layers,quotaWeight_eq_sum_layers]
  have hsub : Finset.range (p-2+1)⊆Finset.range (p+1) := Finset.range_subset_range.mpr (by omega)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (hH i) (by positivity)))
  apply Finset.sum_le_sum
  intro i hi
  unfold atomicLayerWeight
  apply mul_le_mul_of_nonneg_left _ (hH i)
  have hii := Finset.mem_range.mp hi
  rw [show p-2-i+p=p-i+(p-2) by omega,
    ← Nat.choose_symm (show p-i≤p-i+(p-2) by omega),show p-i+(p-2)-(p-i)=p-2 by omega]
  exact_mod_cast choose_le_choose_toward_middle (m:=p-i+(p-2)) (a:=p-2-i) (b:=p-2)
    (by omega) (by omega)

namespace CentralNumerators

theorem G_step_nonpos (N : CentralNumerators) (k : ℕ) {d : ℕ} (hd : d<k)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link)) :
    N.G k (d+1)≤N.G k d := by
  let H := numeratorNormalize (k+1+(k+1)) N.link
  have hH : CoeffNN H := by change CoeffNN (numeratorNormalize (k+1+(k+1)) N.link); rwa [show k+1+(k+1)=2*k+2 by omega]
  have E := right_interval_mass N.link (p:=k+1) (q:=k+1) (d:=d)
    (by omega) (by omega) (c:=0) (by norm_num)
  have E' := right_interval_compl_mass N.link (p:=k+1) (q:=k+1) (d:=d)
    (by omega) (by omega) (c:=0) (by norm_num)
  have EH : alternatingCut d ((3+(0:ℚ))/4)=alternatingCut (d+1) 1 := by rw [alternatingCut_succ_inner]; norm_num
  rw [EH,atomicQuotaMass_zero,zero_sub] at E
  rw [EH,sub_zero,atomicQuotaMass_one] at E'
  have Q := quotaWeight_balanced_first_two_le_last_two hH (p:=k+1-d) (by omega)
  unfold G B
  dsimp only [H] at Q
  linarith only [E,E',Q]

end CentralNumerators

#print axioms CentralNumerators.U_step_nonneg
#print axioms CentralNumerators.V_step_nonneg
#print axioms CentralNumerators.AB_step_nonneg
#print axioms CentralNumerators.G_step_nonpos

end HTTrees.Exterior
