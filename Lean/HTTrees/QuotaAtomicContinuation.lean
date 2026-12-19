module

public import HTTrees.QuotaAtomicMass

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem atomicQuotaMass_zero_success (H : ℚ⟦X⟧) (b : ℕ) (s : ℚ) :
    atomicQuotaMass H 0 b s = if 1≤s then coeff 0 H else 0 := by
  cases b <;> simp [atomicQuotaMass,atomicQuotaLayer,mul_ite]

/-- At cuts that stop before the base failure quota, reserving extra failures
does not alter the atomic law there. The success quota of the cut may be
larger than the effective success quota, because the zero-success atomic
law is independent of the number of failures left. -/
theorem QuotaAdmissibleCut.atomic_reserve_failures {p b : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut p b s) {k : ℕ} (hk : k≤p) (H : ℚ⟦X⟧) (c : ℕ) :
    atomicQuotaMass ((1-X)^c*H) k (b+c) s=atomicQuotaMass H k b s := by
  induction hs generalizing k with
  | zero => rw [atomicQuotaMass_zero,atomicQuotaMass_zero]
  | one => rw [atomicQuotaMass_one,atomicQuotaMass_one,quotaWeight_add_depth]
  | @left p b t h ih =>
    cases k with
    | zero =>
      rw [atomicQuotaMass_zero_success,atomicQuotaMass_zero_success]
      simp only [coeff_zero_eq_constantCoeff,map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul]
    | succ k =>
      have he : t/2≤1/2 := by linarith [h.bounds.2]
      rw [show b+1+c=b+c+1 by omega,atomicQuotaMass_rec,atomicQuotaMass_rec,if_pos he,if_pos he,
        show 2*(t/2)=t by ring,show b+c+1=b+1+c by omega]
      exact ih (by omega)
  | @right p b t h ih =>
    cases k with
    | zero =>
      rw [atomicQuotaMass_zero_success,atomicQuotaMass_zero_success]
      simp only [coeff_zero_eq_constantCoeff,map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul]
    | succ k =>
      rcases eq_or_lt_of_le h.bounds.1 with h0 | hpos
      · subst t
        rw [show (1+(0:ℚ))/2=1/2 by norm_num,show b+1+c=b+c+1 by omega,
          atomicQuotaMass_rec,atomicQuotaMass_rec,if_pos (le_rfl : (1/2:ℚ)≤1/2),
          if_pos (le_rfl : (1/2:ℚ)≤1/2),show 2*(1/2:ℚ)=1 by norm_num,
          atomicQuotaMass_one,atomicQuotaMass_one,show b+c+1=b+1+c by omega,quotaWeight_add_depth]
      · have ht : ¬(1+t)/2≤1/2 := by linarith
        rw [show b+1+c=b+c+1 by omega,atomicQuotaMass_rec,atomicQuotaMass_rec,if_neg ht,if_neg ht,
          show 2*((1+t)/2)-1=t by ring,show b+c+1=b+1+c by omega,quotaWeight_add_depth]
        congr 1
        exact ih hk

/-- Reserved successes can be removed at any cut for the atomic law, in
contrast with a fair continuation. Combine this with failure reservation. -/
theorem QuotaAdmissibleCut.atomic_transport {p b : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut p b s) {k : ℕ} (hk : k≤p) (H : ℚ⟦X⟧) (a c : ℕ) :
    atomicQuotaMass (X^a*((1-X)^c*H)) (k+a) (b+c) s=atomicQuotaMass H k b s := by
  rw [atomicQuotaMass_X_pow_mul,hs.atomic_reserve_failures hk H c]

/-- The non-dyadic alternating cuts also respect reserved failures when
the underlying path cannot use the reserve before exhausting successes. -/
theorem atomic_reserve_failures_alternating (k : ℕ) (H : ℚ⟦X⟧) (c : ℕ) :
    (∀ b, k≤b+1 →
      atomicQuotaMass ((1-X)^c*H) k (b+c) (1/3) = atomicQuotaMass H k b (1/3)) ∧
    (∀ b, k≤b →
      atomicQuotaMass ((1-X)^c*H) k (b+c) (2/3) = atomicQuotaMass H k b (2/3)) := by
  induction k with
  | zero =>
    constructor <;> intro b hb <;>
      rw [atomicQuotaMass_zero_success,atomicQuotaMass_zero_success] <;> norm_num
  | succ k ih =>
    have hthird (b : ℕ) (hb : k+1≤b+1) :
        atomicQuotaMass ((1-X)^c*H) (k+1) (b+c) (1/3) =
          atomicQuotaMass H (k+1) b (1/3) := by
      cases b with
      | zero =>
        have hk : k=0 := by omega
        subst k
        have hbase (P : ℚ⟦X⟧) : atomicQuotaMass P 1 0 (1/3)=0 := by
          norm_num [atomicQuotaMass,Finset.sum_range_succ,atomicQuotaLayer]
        rw [hbase]
        simp only [Nat.zero_add]
        cases c with
        | zero => exact hbase _
        | succ c =>
          rw [atomicQuotaMass_rec,if_pos (by norm_num : (1/3:ℚ)≤1/2),atomicQuotaMass_zero_success]
          norm_num
      | succ b =>
        rw [show b+1+c=b+c+1 by omega,atomicQuotaMass_rec,atomicQuotaMass_rec,
          if_pos (by norm_num : (1/3:ℚ)≤1/2),if_pos (by norm_num : (1/3:ℚ)≤1/2),
          show 2*(1/3:ℚ)=2/3 by norm_num,show b+c+1=b+1+c by omega]
        exact ih.2 (b+1) (by omega)
    refine ⟨hthird,?_⟩
    intro b hb
    cases b with
    | zero => omega
    | succ b =>
      rw [show b+1+c=b+c+1 by omega,atomicQuotaMass_rec,atomicQuotaMass_rec,
        if_neg (by norm_num : ¬(2/3:ℚ)≤1/2),if_neg (by norm_num : ¬(2/3:ℚ)≤1/2),
        show 2*(2/3:ℚ)-1=1/3 by norm_num,show b+c+1=b+1+c by omega,
        quotaWeight_add_depth,hthird b hb]

#print axioms atomic_reserve_failures_alternating

#print axioms QuotaAdmissibleCut.atomic_reserve_failures
#print axioms QuotaAdmissibleCut.atomic_transport

end HTTrees.ForestAnalytic
