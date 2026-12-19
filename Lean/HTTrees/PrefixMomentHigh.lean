module

public import HTTrees.PrefixMomentCertificates
public import HTTrees.PrefixMomentAffine
public import HTTrees.MomentBinom

@[expose] public section

set_option maxRecDepth 8192

namespace HTTrees.ForestAnalytic

/-- Prefix-case cubic coefficients at the standard choice of b. -/
def prefixY (strong : Bool) (a s i j : ℚ) : ℕ → ℚ
  | 0 => (if strong then 620/1000+23/100*j-31/100*i else
      -(20/1000)+205/1000*a-58/1000*s+23/100*j-31/100*i) + (24636/100000)*i
  | 1 => (24636/100000)*(3*i-(i+j+a)+s+3)
  | 2 => (24636/100000)*(-i/3-3*(i+j+a)-s-11/3)
  | 3 => (24636/100000)*((i+j+a)/3+2/3)
  | _ => 0

def prefixJ (strong : Bool) (a s i j p n : ℚ) : ℚ :=
  momentJ firstMoment_f (prefixY strong a s i j) (a+j) p n


private theorem prefix_j_corner0 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 (-6) 0 0 p n := by
  have H : prefixY false 0 (-6) 0 0 = prefixCorner0_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner0_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner0_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner0_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner0_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner0_certificate p hp n hn

private theorem prefix_j_corner1 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 (-6) 9 0 p n := by
  have H : prefixY false 0 (-6) 9 0 = prefixCorner1_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner1_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner1_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner1_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner1_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner1_certificate p hp n hn

private theorem prefix_j_corner2 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 (-6) 0 9 p n := by
  have H : prefixY false 0 (-6) 0 9 = prefixCorner2_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner2_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner2_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner2_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner2_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner2_certificate p hp n hn

private theorem prefix_j_corner3 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 6 0 0 p n := by
  have H : prefixY false 0 6 0 0 = prefixCorner3_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner3_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner3_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner3_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner3_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner3_certificate p hp n hn

private theorem prefix_j_corner4 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 6 9 0 p n := by
  have H : prefixY false 0 6 9 0 = prefixCorner4_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner4_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner4_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner4_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner4_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner4_certificate p hp n hn

private theorem prefix_j_corner5 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 0 6 0 9 p n := by
  have H : prefixY false 0 6 0 9 = prefixCorner5_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner5_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner5_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner5_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner5_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner5_certificate p hp n hn

private theorem prefix_j_corner6 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 (-6) 0 0 p n := by
  have H : prefixY false 2 (-6) 0 0 = prefixCorner6_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner6_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner6_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner6_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner6_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner6_certificate p hp n hn

private theorem prefix_j_corner7 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 (-6) 9 0 p n := by
  have H : prefixY false 2 (-6) 9 0 = prefixCorner7_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner7_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner7_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner7_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner7_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner7_certificate p hp n hn

private theorem prefix_j_corner8 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 (-6) 0 9 p n := by
  have H : prefixY false 2 (-6) 0 9 = prefixCorner8_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner8_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner8_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner8_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner8_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner8_certificate p hp n hn

private theorem prefix_j_corner9 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 6 0 0 p n := by
  have H : prefixY false 2 6 0 0 = prefixCorner9_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner9_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner9_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner9_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner9_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner9_certificate p hp n hn

private theorem prefix_j_corner10 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 6 9 0 p n := by
  have H : prefixY false 2 6 9 0 = prefixCorner10_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner10_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner10_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner10_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner10_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner10_certificate p hp n hn

private theorem prefix_j_corner11 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ false 2 6 0 9 p n := by
  have H : prefixY false 2 6 0 9 = prefixCorner11_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner11_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner11_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner11_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner11_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner11_certificate p hp n hn

private theorem prefix_j_corner12 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ true 2 (-4) 0 0 p n := by
  have H : prefixY true 2 (-4) 0 0 = prefixCorner12_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner12_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner12_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner12_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner12_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner12_certificate p hp n hn

private theorem prefix_j_corner13 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ true 2 (-4) 9 0 p n := by
  have H : prefixY true 2 (-4) 9 0 = prefixCorner13_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner13_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner13_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner13_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner13_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner13_certificate p hp n hn

private theorem prefix_j_corner14 (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < prefixJ true 2 (-4) 0 9 p n := by
  have H : prefixY true 2 (-4) 0 9 = prefixCorner14_Y := by
    funext l
    cases l with | zero => norm_num [prefixY,prefixCorner14_Y] | succ l =>
      cases l with | zero => norm_num [prefixY,prefixCorner14_Y] | succ l =>
        cases l with | zero => norm_num [prefixY,prefixCorner14_Y] | succ l =>
          cases l with | zero => norm_num [prefixY,prefixCorner14_Y] | succ l => rfl
  rw [prefixJ,H]
  norm_num
  exact prefixCorner14_certificate p hp n hn

theorem prefix_J_high_nonneg {a s i j p : ℚ} {n : ℕ}
    (hn : 160 ≤ n) (hp : p ≤ 11/20)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ 9) :
    0 ≤ prefixJ false a s i j p n := by
  let F (a s i j : ℚ) := prefixJ false a s i j p n
  let C₀ := F 0 0 0 0
  let ca := F 1 0 0 0-C₀
  let cs := F 0 1 0 0-C₀
  let ci := F 0 0 1 0-C₀
  let cj := F 0 0 0 1-C₀
  have he (a s i j : ℚ) : F a s i j = C₀+ca*a+cs*s+ci*i+cj*j := by
    norm_num [F,C₀,ca,cs,ci,cj,prefixJ,momentJ,prefixY] <;> ring
  change 0 ≤ F a s i j
  rw [he]
  apply affine_rectangle_triangle_nonneg C₀ ca cs ci cj a s i j ha0 ha2 hs0 hs6 hi hj hij
  intro a' ha' s' hs' ij hij'
  rw [← he a' s' ij.1 ij.2]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha' hs' hij'
  rcases ha' with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases hij' with rfl | rfl | rfl
  all_goals first
    | exact (prefix_j_corner0 p hp n hn).le
    | exact (prefix_j_corner1 p hp n hn).le
    | exact (prefix_j_corner2 p hp n hn).le
    | exact (prefix_j_corner3 p hp n hn).le
    | exact (prefix_j_corner4 p hp n hn).le
    | exact (prefix_j_corner5 p hp n hn).le
    | exact (prefix_j_corner6 p hp n hn).le
    | exact (prefix_j_corner7 p hp n hn).le
    | exact (prefix_j_corner8 p hp n hn).le
    | exact (prefix_j_corner9 p hp n hn).le
    | exact (prefix_j_corner10 p hp n hn).le
    | exact (prefix_j_corner11 p hp n hn).le

theorem prefix_J_high_strong_nonneg {i j p : ℚ} {n : ℕ}
    (hn : 160 ≤ n) (hp : p ≤ 11/20) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ 9) :
    0 ≤ prefixJ true 2 (-4) i j p n := by
  let F (i j : ℚ) := prefixJ true 2 (-4) i j p n
  have h₀ : 0 ≤ F 0 0 := (prefix_j_corner12 p hp n hn).le
  have h₁ : 0 ≤ F 9 0 := (prefix_j_corner13 p hp n hn).le
  have h₂ : 0 ≤ F 0 9 := (prefix_j_corner14 p hp n hn).le
  have he : F i j = ((9-i-j)/9)*F 0 0+(i/9)*F 9 0+(j/9)*F 0 9 := by
    norm_num [F,prefixJ,momentJ,prefixY] <;> ring
  change 0 ≤ F i j
  rw [he]
  have h : 0 ≤ 9-i-j := by linarith
  positivity

#print axioms prefix_J_high_nonneg
#print axioms prefix_J_high_strong_nonneg

end HTTrees.ForestAnalytic
