module

public import HTTrees.SpectralBinomialMoments
public import HTTrees.SpectralG2

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

def spectralF (u : ℚ) : ℚ := u^2+(17/4)*u^8

theorem spectral_budget_eq_moments (P : Finset (Finset ℕ)) (s : ℕ) (hs : 2 ≤ s)
    (H : ℚ⟦X⟧) (hC : ∀ j  ≤  s, (markerMultiplicity P (2*s) j:ℚ)=coeff j H)
    (W : ℚ) (hW : ∑ j∈Finset.range (s+1),spectralBaseWeight P s s j=W) (hW0 : W≠0) :
    W*spectralOutputBudget P s =
      ∑ j∈Finset.range (s+2), coeff j H*spectralMomentCount (s+1) j*
        (spectralMomentT (s+1) j-spectralMomentZ (s+1) j)*
        spectralF ((spectralMomentU (s+1) j-1/((s+1:ℕ):ℚ))/(1-1/((s+1:ℕ):ℚ))) := by
  unfold spectralOutputBudget
  rw [hW,mul_div_cancel₀ _ hW0,Finset.sum_range_succ (n:=s+1)]
  have et : spectralMomentT (s+1) (s+1)=0 := by simp [spectralMomentT,spectralMomentU]
  have ez : spectralMomentZ (s+1) (s+1)=0 := by simp [spectralMomentZ,et]
  rw [et,ez,sub_zero,mul_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have Hj := Finset.mem_range.mp hj
  rw [mul_assoc (coeff j H),spectral_moment_c_diff (by omega : 2 ≤ s+1) Hj,
    spectral_moment_ratio_eq (by omega : 2 ≤ s+1) Hj,
    show 2*(s+1)-2-j=2*s-j by omega,show s+1-1-j=s-j by omega,show s+1-1=s by omega]
  unfold spectralBaseWeight spectralF
  rw [hC j (by omega)]
  ring

#print axioms spectral_budget_eq_moments
end HTTrees
