module

public import HTTrees.SpectralMarkerWeights

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

theorem spectralDensity_antiOn {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {q s a b : ℕ} (hs : 2  ≤  s) (hq : q  ≤  s+1) (hab : a  ≤  b) (hb : b  ≤  q) :
    spectralDensity P q s b  ≤  spectralDensity P q s a := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact le_rfl
  | succ b ih =>
    by_cases h : a=b+1
    · simp [h]
    · exact (spectralDensity_step hP hs hq hb).trans (ih (by omega) (by omega))

theorem spectralDensity_antitone_clamp {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {q s : ℕ} (hs : 2  ≤  s) (hq : q  ≤  s+1) :
    Antitone (fun j => spectralDensity P q s (min j q)) :=
  fun _ _ hab=>spectralDensity_antiOn hP hs hq (min_le_min_right q hab) (min_le_right _ _)

theorem spectralWeight_next {P : Finset (Finset ℕ)} {s j : ℕ} (hj : j  ≤  s) :
    spectralBaseWeight P (s+1) s j =
      spectralBaseWeight P s s j*((s:ℚ)/((s-j+1:ℕ):ℚ)) := by
  have HC := congrArg (fun x : ℕ=>(x:ℚ)) (Nat.choose_succ_right_eq (2*s-j) (s-j))
  rw [show 2*s-j-(s-j)=s by omega,show s-j+1=s+1-j by omega] at HC
  have HP : (0:ℚ)<((s-j+1:ℕ):ℚ) := by exact_mod_cast (show 0<s-j+1 by omega)
  unfold spectralBaseWeight
  rw [←mul_div_assoc]
  apply (eq_div_iff HP.ne').mpr
  rw [mul_assoc,show s+1-j=s-j+1 by omega]
  have C : ((2*s-j).choose (s-j+1):ℚ)*((s-j+1:ℕ):ℚ)
      = ((2*s-j).choose (s-j):ℚ)*(s:ℚ) := by
    simpa only [show s+1-j=s-j+1 by omega,Nat.cast_mul] using HC
  rw [C,←mul_assoc]

theorem spectral_weighted_upper_rank {P J : Finset (Finset ℕ)} {s : ℕ} (hs : 2  ≤  s)
    (hJ : ShiftedFaces J) :
    let D := Finset.range (s+1)
    let w := spectralBaseWeight P s s
    let W := spectralBaseWeight P (s+1) s
    (∑ j∈D, w j) * (∑ j∈Finset.range (s+2), W j*spectralDensity J (s+1) s j)
      ≤  (∑ j∈Finset.range (s+2), W j) * (∑ j∈D, w j*spectralDensity J (s+1) s j) := by
  intro D w W
  let v (j : ℕ) := (s:ℚ)/((s-min j s+1:ℕ):ℚ)
  let f (j : ℕ) := spectralDensity J (s+1) s j
  let fc (j : ℕ) := f (min j (s+1))
  have vm : Monotone v := by
    intro a b hab
    unfold v
    apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast (show 0<s-min b s+1 by omega)
    · exact_mod_cast (show s-min b s+1 ≤ s-min a s+1 by
        have := min_le_min_right s hab; omega)
  have fm : Antitone fc := spectralDensity_antitone_clamp hJ hs le_rfl
  have w0 (j : ℕ) : 0 ≤ w j := by unfold w spectralBaseWeight; positivity
  have W0 (j : ℕ) : 0 ≤ W j := by unfold W spectralBaseWeight; positivity
  have weight (j : ℕ) (hj : j∈D) : W j=w j*v j := by
    have H : j ≤ s := by dsimp [D] at hj; have := Finset.mem_range.mp hj; omega
    dsimp only [v]
    rw [min_eq_left H]
    exact spectralWeight_next H
  have EF (j : ℕ) (hj : j∈D) : fc j=f j := by
    have H : j ≤ s+1 := by dsimp [D] at hj; have := Finset.mem_range.mp hj; omega
    dsimp only [fc]
    rw [min_eq_left H]
  have C := weighted_antitone_sum D w v fc (fun j _=>w0 j) vm fm
  have K : (∑ j∈D, w j*f (s+1)) ≤ ∑ j∈D, w j*f j := by
    apply Finset.sum_le_sum
    intro j hj
    have H : j ≤ s+1 := by dsimp [D] at hj; have := Finset.mem_range.mp hj; omega
    exact mul_le_mul_of_nonneg_left (spectralDensity_antiOn hJ hs le_rfl H le_rfl) (w0 j)
  simp only [← Finset.sum_mul] at K
  simp only [D,Finset.sum_range_succ (n:=s+1)]
  change (∑ j∈D, w j)*((∑ j∈D, W j*f j)+W (s+1)*f (s+1))  ≤ 
    ((∑ j∈D, W j)+W (s+1))*(∑ j∈D, w j*f j)
  rw [mul_add,add_mul]
  apply add_le_add
  · have LL : (∑ j∈D, w j*v j*fc j) = ∑ j∈D, W j*f j :=
      Finset.sum_congr rfl (fun j hj=>by rw [EF j hj,← weight j hj])
    have RR : (∑ j∈D, w j*fc j) = ∑ j∈D, w j*f j :=
      Finset.sum_congr rfl (fun j hj=>by rw [EF j hj])
    rw [LL,RR,← Finset.sum_congr rfl weight] at C
    exact C
  · convert mul_le_mul_of_nonneg_left K (W0 (s+1)) using 1
    ring

#print axioms spectral_weighted_upper_rank
end HTTrees
