module

public import HTTrees.MomentBinom
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem chooseMoments_two_normalized {K B : ℕ} (hB : 2≤B) :
    let n := K+B
    let p : ℚ := (K : ℚ)/n
    let q : ℚ := if K=0 then 0 else (K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1))
    chooseMoment n K 1=chooseMoment n K 0*p ∧
      chooseMoment n K 2=chooseMoment n K 0*q := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  have hn : (1 : ℚ)<n := by exact_mod_cast (show 1<n by dsimp [n]; omega)
  have hn0 : (n : ℚ)≠0 := by positivity
  have hn1 : ((n : ℚ)-1)≠0 := ne_of_gt (sub_pos.mpr hn)
  have H0 := chooseMoment_succ_mul (n:=n) (K:=K) (j:=0) (by omega)
  simp only [Nat.sub_zero] at H0
  have HC : chooseMoment n K 1=chooseMoment n K 0*p := by
    apply (mul_left_injective₀ hn0)
    dsimp [p]
    field_simp
    linarith only [H0]
  have H1 := chooseMoment_succ_mul (n:=n) (K:=K) (j:=1) (by omega)
  rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one,HC] at H1
  refine ⟨HC,?_⟩
  by_cases h : K=0
  · simp [h,chooseMoment]
  · have H : ((K-1 : ℕ) : ℚ)=(K : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [H] at H1
    change chooseMoment n K 2=chooseMoment n K 0*(if K=0 then 0 else
      (K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1)))
    rw [ite_eq_right h,← mul_div_assoc]
    apply (eq_div_iff (mul_ne_zero hn0 hn1)).mpr
    dsimp [p] at H1
    field_simp at H1
    linarith only [H1]

theorem templateMoment_two_deficit {K B : ℕ} (hB : 2≤B) :
    let n := K+B
    let p : ℚ := (K : ℚ)/n
    let q : ℚ := if K=0 then 0 else (K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1))
    p^2-q≤(4/27)/((B : ℚ)-1) := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  have hn : (1 : ℚ)<n := by exact_mod_cast (show 1<n by dsimp [n]; omega)
  have hn0 : (n : ℚ)≠0 := by positivity
  have hn1 : ((n : ℚ)-1)≠0 := ne_of_gt (sub_pos.mpr hn)
  have hBp : (1 : ℚ)<B := by exact_mod_cast (show 1<B by omega)
  change p^2-(if K=0 then 0 else _)≤_
  by_cases hK : K=0
  · subst K
    norm_num [p]
    positivity
  rw [ite_eq_right hK]
  have Hp : (n : ℚ)*p=K := by dsimp [p]; field_simp
  have Hn : (n : ℚ)=(K : ℚ)+B := by dsimp [n]; push_cast; rfl
  have Hp0 : 0≤p := by dsimp [p]; positivity
  have Hp1 : p≤1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast Nat.le_add_right K B)
  have Hdef : p^2-(K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1)) =
      p*(1-p)/((n : ℚ)-1) := by
    rw [← Hp]
    field_simp
    ring
  have HC : p*(1-p)^2≤4/27 := by
    have H := mul_nonneg (sq_nonneg (p-1/3)) (by linarith : 0≤4/3-p)
    nlinarith only [H]
  rw [Hdef]
  apply (div_le_div_iff₀ (sub_pos.mpr hn) (sub_pos.mpr hBp)).mpr
  have HT : (B : ℚ)-1≤((n : ℚ)-1)*(1-p) := by nlinarith only [Hp,Hn,Hp0]
  calc
    _ ≤ p*(1-p)*(((n : ℚ)-1)*(1-p)) :=
      mul_le_mul_of_nonneg_left HT (mul_nonneg Hp0 (sub_nonneg.mpr Hp1))
    _ = (p*(1-p)^2)*((n : ℚ)-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right HC (sub_nonneg.mpr hn.le)

def row1W (right : Bool) (r : ℕ) : ℕ→ℚ
  | 0 => (r : ℚ)*(if right then 3003125/10000000 else 75625/1000000)+34/100
  | 1 => (r : ℚ)*(145/100-(if right then 3 else 2))
  | 2 => (r : ℚ)*(if right then 2 else 1)
  | _ => 0

/-- The first affine row, including the low-rank cases with the larger
quadratic deficit for the link term. -/
theorem template_firstRow_phi_test (right : Bool) {K r : ℕ} (hK : K<r) (hr : 5≤ r) :
    let B := r-1+(if right then 1 else 0)
    0≤phi K (K+B) (momentCubic (row1W right r)) := by
  let B := r-1+(if right then 1 else 0)
  change 0≤phi K (K+B) (momentCubic (row1W right r))
  by_cases hlarge : 8≤ r
  · let n := K+B
    let p : ℚ := (K : ℚ)/n
    let q : ℚ := if K=0 then 0 else (K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1))
    have HB : 2≤B := by dsimp [B]; cases right <;> simp <;> omega
    obtain ⟨H1,H2⟩ := chooseMoments_two_normalized (K:=K) HB
    rw [phi_momentCubic (Nat.le_add_right K B),H1,H2]
    have HD : p^2-q≤(4/27)/((B : ℚ)-1) := templateMoment_two_deficit (K:=K) HB
    have Hr : (0 : ℚ)<r := by positivity
    have Hr' : (8 : ℚ)≤ r := by exact_mod_cast hlarge
    have HC : (0 : ℚ) ≤ chooseMoment n K 0 := by rw [chooseMoment_zero]; positivity
    have Ha : 0≤ row1W right r 0+row1W right r 1*p+row1W right r 2*q := by
      cases right
      · have hb : (B : ℚ)=(r : ℚ)-1 := by change ((r-1 : ℕ) : ℚ) = _; rw [Nat.cast_sub (by omega),Nat.cast_one]
        rw [hb] at HD
        have Hd : (r : ℚ)*(p^2-q)≤34/100 := by
          have H := (mul_le_mul_of_nonneg_left HD Hr.le).trans (show (r : ℚ)*((4/27)/((r : ℚ)-1-1))≤34/100 by
            rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
            linarith)
          exact H
        norm_num [row1W]
        nlinarith only [Hd,mul_nonneg Hr.le (sq_nonneg (p-11/40))]
      · have hb : (B : ℚ)=r := by change ((r-1+1 : ℕ) : ℚ) = _; exact_mod_cast Nat.sub_add_cancel (by omega : 1≤ r)
        rw [hb] at HD
        have Hd : 2*(r : ℚ)*(p^2-q)≤34/100 := by
          have H := (mul_le_mul_of_nonneg_left HD (show 0≤2*(r : ℚ) by positivity)).trans
            (show 2*(r : ℚ)*((4/27)/((r : ℚ)-1))≤34/100 by
              rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
              linarith)
          exact H
        norm_num [row1W]
        nlinarith only [Hd,mul_nonneg Hr.le (sq_nonneg (p-31/80))]
    have he : row1W right r 3=0 := by cases right <;> rfl
    rw [he,zero_mul,add_zero]
    change 0≤ row1W right r 0*chooseMoment n K 0+
      row1W right r 1*(chooseMoment n K 0*p)+row1W right r 2*(chooseMoment n K 0*q)
    have H := mul_nonneg HC Ha
    linarith only [H]
  · change 0≤phi K (K+(r-1+(if right then 1 else 0))) (momentCubic (row1W right r))
    rw [phi_momentCubic (Nat.le_add_right _ _)]
    cases right <;> interval_cases r <;> interval_cases K <;> norm_num [row1W,chooseMoment,Nat.choose]

#print axioms template_firstRow_phi_test

end HTTrees.ForestAnalytic
