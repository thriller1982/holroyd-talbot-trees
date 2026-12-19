module

public import HTTrees.PolynomialMomentCertificate

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem clearedMoment_forward_eval (d s n : ℕ) (f Y : ℕ → ℚ) (u p : ℚ) :
    (fwdDiff (1 : ℚ))^[s] (clearedMomentPoly d f Y u p).eval (n : ℚ) =
      ∑ i ∈ Finset.range (s+1), ((-1 : ℚ)^(s-i)*(s.choose i : ℚ))*
        (∑ j ∈ Finset.range (d+1),((((n : ℚ)+i)*(1-p)+u)*f j+Y j)*
          ratFalling (((n : ℚ)+i)*p) j*ratFalling (((n : ℚ)+i)-j) (d-j)) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [zsmul_eq_mul,nsmul_eq_mul,mul_one,eval_clearedMomentPoly]
  push_cast
  norm_num

end HTTrees.ForestAnalytic
