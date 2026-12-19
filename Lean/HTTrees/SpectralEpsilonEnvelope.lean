module

public import HTTrees.SpectralEpsilonFactors
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace HTTrees

open scoped BigOperators

def epsilonDir (q e : ℚ) (i : ℕ) : ℚ :=
  ∏ j∈Finset.range (i-1), (epsilonA q e (j+1))^2

def epsilonRect (q e f : ℚ) (i : ℕ) : ℚ :=
  epsilonB q e f 0*epsilonB q e f 1*
    ∏ j∈Finset.range (i-2), epsilonA q e (j+2)*epsilonB q e f (j+2)

theorem spectral_epsilon_D {s k i : ℕ} (hs : 61 ≤ s) (hk : k+1 < s) (hi : i ≤ k) (hi1 : 1 ≤ i)
    {q e : ℚ} (hq : (k:ℚ)/s ≤ q) (hq1 : q ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1/(s:ℚ)) :
    spectralDir k s i ≤ ((k:ℚ)/s)^2*epsilonDir q e i := by
  induction i with
  | zero => omega
  | succ i IH =>
    by_cases h : i=0
    · subst i
      simp [spectralDir,epsilonDir,fallingRatio]
    · have hI : i ≤ k := by omega
      have hI1 : 1 ≤ i := by omega
      have D := IH hI hI1
      have E := epsilonA_upper hs hk (show i < k by omega) hq hq1 he0 he
      have Q := pow_le_pow_left₀ (show 0 ≤ ((k-i:ℕ):ℚ)/(s-i:ℕ) by positivity) E 2
      have Pow := mul_le_mul D Q (sq_nonneg _) (show 0 ≤ ((k:ℚ)/s)^2*epsilonDir q e i by
        unfold epsilonDir
        exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _=>sq_nonneg _))
      rw [spectralDir,fallingRatio_succ (by omega : i < s),mul_pow,mul_comm]
      unfold epsilonDir
      rw [show i+1-1=(i-1)+1 by omega,Finset.prod_range_succ,show i-1+1=i by omega,←mul_assoc]
      exact Pow

theorem spectral_epsilon_E {s k i : ℕ} (hs : 61 ≤ s) (hk : k+1 < s) (hi : i ≤ k) (hi2 : 2 ≤ i)
    {q e f : ℚ} (hq : (k:ℚ)/s ≤ q) (hq1 : q ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1/(s:ℚ))
    (hf : 1/(s:ℚ) ≤ f) (hf1 : f ≤ 1/61) :
    spectralRect k s i ≤ ((k:ℚ)/s)^2*epsilonRect q e f i := by
  have B (j : ℕ) : 0 ≤ epsilonB q e f j := le_max_left _ _
  have A (j : ℕ) : 0 ≤ epsilonA q e j := le_max_left _ _
  induction i with
  | zero => omega
  | succ i IH =>
    by_cases h : i=1
    · subst i
      have X := epsilonB_upper hs hk (show 0<k by omega) hq he hf hf1
      have Y := epsilonB_upper hs hk (show 1<k by omega) hq he hf hf1
      have Z := falling_factor_antitone (show k≤s by omega) (show (0:ℕ)≤1 by omega)
        (show 1≤k by omega) (show 1<s by omega)
      simp only [Nat.sub_zero] at X Z
      have P := mul_le_mul Z Y (by positivity) (by positivity)
      have Q := mul_le_mul (le_refl ((k:ℚ)/s)) X (by positivity) (by positivity)
      have U := mul_le_mul P Q (by positivity) (mul_nonneg (by positivity) (B 1))
      unfold spectralRect epsilonRect
      rw [fallingRatio_succ (by omega : 1<s),fallingRatio_succ (by omega : 1<s-1),
        fallingRatio_succ (by omega : 0<s),fallingRatio_succ (by omega : 0<s-1)]
      simp only [Nat.sub_zero,fallingRatio,Nat.descFactorial_zero,Nat.cast_one,div_one,mul_one,
        show 1+1-2=0 by omega,Finset.prod_range_zero]
      convert U using 1 <;> ring
    · have hI : i ≤ k := by omega
      have hI2 : 2 ≤ i := by omega
      have D := IH hI hI2
      have E := epsilonA_upper hs hk (show i < k by omega) hq hq1 he0 he
      have F := epsilonB_upper hs hk (show i < k by omega) hq he hf hf1
      have Q := mul_le_mul E F (by positivity) (A i)
      have Pow := mul_le_mul D Q (by positivity) (show 0 ≤ ((k:ℚ)/s)^2*epsilonRect q e f i by
        unfold epsilonRect
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (B 0) (B 1))
          (Finset.prod_nonneg fun j _=>mul_nonneg (A _) (B _))))
      rw [spectralRect,fallingRatio_succ (by omega : i < s),fallingRatio_succ (by omega : i < s-1)]
      unfold epsilonRect
      rw [show i+1-2=(i-2)+1 by omega,Finset.prod_range_succ,show i-2+2=i by omega]
      unfold spectralRect epsilonRect at Pow
      convert Pow using 1 <;> ring

def epsilonCorrection (p q e f : ℚ) (i : ℕ) : ℚ :=
  let c := 1-p^3+q^2*f/2+q^3*f/(2*(1-f))
  max 0 (c*((i:ℚ)*(1-((i:ℚ)-1)*e/(1+q)))-1)

theorem epsilonCorrection_upper {s k i : ℕ} (hs : 61 ≤ s) (hk : 0 < k) (hks : k+1 < s)
    (hi : 2 ≤ i) (hik : i ≤ k) {p q e f : ℚ}
    (hp : 0 ≤ p) (hpu : p ≤ (k:ℚ)/s) (huq : (k:ℚ)/s ≤ q)
    (he0 : 0 ≤ e) (he : e ≤ 1/(s:ℚ)) (hf : 1/(s:ℚ) ≤ f) (hf1 : f ≤ 1/61)
    (hb : 1 ≤ spectralC k s*spectralHarmonicIndex k s i) :
    (1-spectralC k s*spectralHarmonicIndex k s i)^2 ≤ (epsilonCorrection p q e f i)^2 := by
  let u : ℚ := (k:ℚ)/s
  let c : ℚ := 1-p^3+q^2*f/2+q^3*f/(2*(1-f))
  have sp : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have f0 : 0 ≤ f := (by positivity : 0 ≤ 1/(s:ℚ)).trans hf
  have u0 : 0 ≤ u := hp.trans hpu
  have q0 : 0 ≤ q := u0.trans huq
  have rp : (0:ℚ)<(s:ℚ)-1 := by exact_mod_cast (show 0<((s:ℤ)-1) by omega)
  have Fp : 0<1-f := by linarith
  have cpos := spectralC_nonnegative hk (by omega : k<s)
  have C : spectralC k s ≤ c := by
    have H := spectralC_eq_split hk (by omega : k<s)
    change spectralC k s=1-u^3+u^2/(2*(s:ℚ))+u^3/(2*((s:ℚ)-1)) at H
    rw [H]
    have Q2 := pow_le_pow_left₀ u0 huq 2
    have Q3 := pow_le_pow_left₀ u0 huq 3
    have P3 := pow_le_pow_left₀ hp hpu 3
    have E1 : u^2/(2*(s:ℚ)) ≤ q^2*f/2 := by
      have := mul_le_mul Q2 hf (by positivity) (sq_nonneg _)
      linarith only [show u^2/(2*(s:ℚ))=u^2*(1/(s:ℚ))/2 by ring,this]
    have E2 : u^3/(2*((s:ℚ)-1)) ≤ q^3*f/(2*(1-f)) := by
      have r : 1/((s:ℚ)-1) ≤ f/(1-f) := by
        apply (div_le_div_iff₀ rp Fp).mpr
        have J := (div_le_iff₀ sp).mp hf
        linarith
      have := mul_le_mul Q3 r (by positivity) (pow_nonneg q0 _)
      linarith only [show u^3/(2*((s:ℚ)-1))=u^3*(1/((s:ℚ)-1))/2 by field_simp,
        show q^3*f/(2*(1-f))=q^3*(f/(1-f))/2 by field_simp,this]
    dsimp [c]
    linarith only [E1,E2,P3]
  have I0 : 0 ≤ spectralHarmonicIndex k s i := by
    have J : (i:ℚ) ≤ k := by exact_mod_cast hik
    unfold spectralHarmonicIndex
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have I : spectralHarmonicIndex k s i ≤ (i:ℚ)*(1-((i:ℚ)-1)*e/(1+q)) := by
    have Eq : spectralHarmonicIndex k s i=(i:ℚ)*(1-((i:ℚ)-1)*(1/(s:ℚ))/(1+u)) := by
      unfold spectralHarmonicIndex
      dsimp [u]
      have h1 : (0:ℚ)<(s:ℚ)+k := by positivity
      field_simp [sp.ne',h1.ne']
      <;> ring
    rw [Eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_sub_left
    have iP : 0 ≤ (i:ℚ)-1 := by
      have : (2:ℚ) ≤ i := by exact_mod_cast hi
      linarith
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he iP) (by positivity)
    linarith
  have U := mul_le_mul C I I0 (cpos.trans C)
  rw [←neg_sq (1-spectralC k s*spectralHarmonicIndex k s i),neg_sub]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hb)
  exact (sub_le_sub_right U 1).trans (le_max_right _ _)

def spectralEpsilonCell (p q e f : ℚ) (i : ℕ) : Prop :=
  epsilonDir q e i+(17/4)*epsilonRect q e f i*(epsilonCorrection p q e f i)^2 ≤ 1+(17/4)*p^6

theorem spectral_epsilon_cell {s k i : ℕ} (hs : 61 ≤ s) (hk : 0 < k) (hks : k+1 < s)
    (hi : 2 ≤ i) (hik : i ≤ k) {p q e f : ℚ}
    (hp : 0 ≤ p) (hpu : p ≤ (k:ℚ)/s) (huq : (k:ℚ)/s ≤ q) (hq : q ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ 1/(s:ℚ)) (hf : 1/(s:ℚ) ≤ f) (hf1 : f ≤ 1/61)
    (hb : 1 ≤ spectralC k s*spectralHarmonicIndex k s i) (hc : spectralEpsilonCell p q e f i) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  let u : ℚ := (k:ℚ)/s
  have D := spectral_epsilon_D hs hks hik (by omega) huq hq he0 he
  have E := spectral_epsilon_E hs hks hik hi huq hq he0 he hf hf1
  have C := epsilonCorrection_upper hs hk hks hi hik hp hpu huq he0 he hf hf1 hb
  have H := add_le_add D (mul_le_mul (mul_le_mul_of_nonneg_left E (show (0:ℚ)≤17/4 by norm_num)) C
    (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by
      unfold epsilonRect
      exact mul_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        (Finset.prod_nonneg fun j _=>mul_nonneg (le_max_left _ _) (le_max_left _ _))))))
  have Hc := mul_le_mul_of_nonneg_left hc (sq_nonneg u)
  have Hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpu 6) (show (0:ℚ)≤17/4 by norm_num)
  calc
    _ ≤ u^2*(epsilonDir q e i+(17/4)*epsilonRect q e f i*(epsilonCorrection p q e f i)^2) := by
      convert H using 1; dsimp only [u]; ring
    _ ≤ u^2*(1+(17/4)*p^6) := Hc
    _ ≤ u^2*(1+(17/4)*u^6) := mul_le_mul_of_nonneg_left (add_le_add le_rfl Hp) (sq_nonneg u)
    _ = _ := by dsimp only [u]; ring

#print axioms spectral_epsilon_cell
#print axioms spectral_epsilon_D
#print axioms spectral_epsilon_E
#print axioms epsilonCorrection_upper
end HTTrees
