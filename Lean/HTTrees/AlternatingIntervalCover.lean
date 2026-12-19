module

public import HTTrees.ExteriorAtomicInterpolation

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem alternatingCut_affine (d : ℕ) (s : ℚ) :
    alternatingCut d s = 2/3+(1/4:ℚ)^d*(s-2/3) := by
  induction d with
  | zero => simp [alternatingCut]
  | succ d ih =>
    rw [alternatingCut,ih,pow_succ]
    ring

theorem alternatingCut_strictMono (d : ℕ) : StrictMono (alternatingCut d) := by
  intro x y h
  rw [alternatingCut_affine,alternatingCut_affine]
  have H := mul_lt_mul_of_pos_left (sub_lt_sub_right h (2/3)) (pow_pos (by norm_num : (0:ℚ)<1/4) d)
  linarith only [H]

theorem alternating_left_strictMono : StrictMono (fun d => alternatingCut d 0) := by
  apply strictMono_nat_of_lt_succ
  intro d
  rw [alternatingCut_succ_inner]
  exact alternatingCut_strictMono d (by norm_num)

theorem alternating_right_strictAnti : StrictAnti (fun d => alternatingCut d 1) := by
  apply strictAnti_nat_of_succ_lt
  intro d
  rw [alternatingCut_succ_inner]
  exact alternatingCut_strictMono d (by norm_num)

noncomputable def alternatingCutInv (d : ℕ) (s : ℚ) := (s-2/3)/(1/4:ℚ)^d+2/3

theorem alternatingCut_apply_inv (d : ℕ) (s : ℚ) :
    alternatingCut d (alternatingCutInv d s) = s := by
  rw [alternatingCut_affine,alternatingCutInv,add_sub_cancel_right,
    mul_div_cancel₀ _ (show (1/4:ℚ)^d≠0 by positivity)]
  ring

theorem alternatingCut_inv_le_iff (d : ℕ) (s t : ℚ) :
    alternatingCutInv d s≤t ↔ s≤alternatingCut d t := by
  rw [← (alternatingCut_strictMono d).le_iff_le,alternatingCut_apply_inv]

theorem alternatingCut_inv_lt_iff (d : ℕ) (s t : ℚ) :
    alternatingCutInv d s<t ↔ s<alternatingCut d t := by
  rw [← (alternatingCut_strictMono d).lt_iff_lt,alternatingCut_apply_inv]

theorem alternatingCut_le_inv_iff (d : ℕ) (s t : ℚ) :
    t≤alternatingCutInv d s ↔ alternatingCut d t≤s := by
  rw [← (alternatingCut_strictMono d).le_iff_le,alternatingCut_apply_inv]

theorem alternatingCut_lt_inv_iff (d : ℕ) (s t : ℚ) :
    t<alternatingCutInv d s ↔ alternatingCut d t<s := by
  rw [← (alternatingCut_strictMono d).lt_iff_lt,alternatingCut_apply_inv]

theorem alternating_left_interval_cover (k : ℕ) {s : ℚ} (hs₀ : 0≤s) (hs : s<2/3) :
    (∃ d<k, ∃ c : ℚ, 0≤c ∧ c<1 ∧ s=alternatingCut d (c/2)) ∨
      ∃ c : ℚ, 0≤c ∧ c<2/3 ∧ s=alternatingCut k c := by
  have H (k : ℕ) : (∃ d<k, alternatingCut d 0≤s ∧ s<alternatingCut (d+1) 0) ∨
      alternatingCut k 0≤s := by
    induction k with
    | zero => exact Or.inr hs₀
    | succ k ih =>
      rcases ih with ⟨d,hd,h₀,h₁⟩|h
      · exact Or.inl ⟨d,by omega,h₀,h₁⟩
      · rcases lt_or_ge s (alternatingCut (k+1) 0) with h'|h'
        · exact Or.inl ⟨k,by omega,h,h'⟩
        · exact Or.inr h'
  rcases H k with ⟨d,hd,h₀,h₁⟩|h
  · have E : alternatingCut (d+1) 0=alternatingCut d (1/2) := by rw [alternatingCut_succ_inner]; norm_num
    have hc₀ := (alternatingCut_le_inv_iff d s 0).2 h₀
    have hc₁ := (alternatingCut_inv_lt_iff d s (1/2)).2 (E ▸ h₁)
    exact Or.inl ⟨d,hd,2*alternatingCutInv d s,by linarith,by linarith,
      by rw [show 2*alternatingCutInv d s/2=alternatingCutInv d s by ring,alternatingCut_apply_inv]⟩
  · have hc₀ := (alternatingCut_le_inv_iff k s 0).2 h
    have hc₁ := (alternatingCut_inv_lt_iff k s (2/3)).2 (by
      rwa [Exterior.CentralNumerators.alternatingCut_fixed_twoThirds])
    exact Or.inr ⟨alternatingCutInv k s,hc₀,hc₁,(alternatingCut_apply_inv k s).symm⟩

theorem alternating_right_interval_cover (k : ℕ) {s : ℚ} (hs₀ : (2/3:ℚ)≤s) (hs : s≤1) :
    (∃ d<k, ∃ c : ℚ, 0<c ∧ c≤1 ∧ s=alternatingCut d ((3+c)/4)) ∨
      ∃ c : ℚ, (2/3:ℚ)≤c ∧ c≤1 ∧ s=alternatingCut k c := by
  have H (k : ℕ) : (∃ d<k, s≤alternatingCut d 1 ∧ alternatingCut (d+1) 1<s) ∨
      s≤alternatingCut k 1 := by
    induction k with
    | zero => exact Or.inr hs
    | succ k ih =>
      rcases ih with ⟨d,hd,h₀,h₁⟩|h
      · exact Or.inl ⟨d,by omega,h₀,h₁⟩
      · rcases le_or_gt s (alternatingCut (k+1) 1) with h'|h'
        · exact Or.inr h'
        · exact Or.inl ⟨k,by omega,h,h'⟩
  rcases H k with ⟨d,hd,h₀,h₁⟩|h
  · have E : alternatingCut (d+1) 1=alternatingCut d (3/4) := by rw [alternatingCut_succ_inner]; norm_num
    have hc₀ := (alternatingCut_lt_inv_iff d s (3/4)).2 (E ▸ h₁)
    have hc₁ := (alternatingCut_inv_le_iff d s 1).2 h₀
    exact Or.inl ⟨d,hd,4*alternatingCutInv d s-3,by linarith,by linarith,
      by rw [show (3+(4*alternatingCutInv d s-3))/4=alternatingCutInv d s by ring,alternatingCut_apply_inv]⟩
  · have hc₀ := (alternatingCut_le_inv_iff k s (2/3)).2 (by
      rwa [Exterior.CentralNumerators.alternatingCut_fixed_twoThirds])
    have hc₁ := (alternatingCut_inv_le_iff k s 1).2 h
    exact Or.inr ⟨alternatingCutInv k s,hc₀,hc₁,(alternatingCut_apply_inv k s).symm⟩

#print axioms alternating_left_interval_cover
#print axioms alternating_right_interval_cover

end HTTrees.ForestAnalytic
