module

public import HTTrees.ForestMomentMixture

@[expose] public section

namespace HTTrees.ForestAnalytic

/-- Clear the two binomial denominators in a cubic moment test. -/
def momentJ (f Y : ℕ → ℚ) (u p n : ℚ) : ℚ :=
  let W := fun j => (n*(1-p)+u)*f j+Y j
  (W 0+p*W 1)*(n-1)*(n-2) +
    W 2*p*(n*p-1)*(n-2) + W 3*p*(n*p-1)*(n*p-2)

def forward0 (P : ℚ → ℚ) (n : ℚ) := P n
def forward1 (P : ℚ → ℚ) (n : ℚ) := P (n+1)-P n
def forward2 (P : ℚ → ℚ) (n : ℚ) := P (n+2)-2*P (n+1)+P n
def forward3 (P : ℚ → ℚ) (n : ℚ) := P (n+3)-3*P (n+2)+3*P (n+1)-P n

theorem momentJ_newton (f Y : ℕ → ℚ) (u p n x : ℚ) :
    momentJ f Y u p (n+x) =
      forward0 (momentJ f Y u p) n + x*forward1 (momentJ f Y u p) n +
      x*(x-1)/2*forward2 (momentJ f Y u p) n +
      x*(x-1)*(x-2)/6*forward3 (momentJ f Y u p) n := by
  unfold forward0 forward1 forward2 forward3 momentJ
  ring

theorem momentJ_pos_of_forward (f Y : ℕ → ℚ) (u p : ℚ) {n₀ n : ℕ} (hn : n₀ ≤ n)
    (h₀ : 0 < forward0 (momentJ f Y u p) n₀)
    (h₁ : 0 ≤ forward1 (momentJ f Y u p) n₀)
    (h₂ : 0 ≤ forward2 (momentJ f Y u p) n₀)
    (h₃ : 0 ≤ forward3 (momentJ f Y u p) n₀) :
    0 < momentJ f Y u p n := by
  let d : ℕ := n-n₀
  let x : ℚ := d
  have he : (n : ℚ) = (n₀ : ℚ)+x := by
    dsimp [x,d]
    rw [Nat.cast_sub hn]
    ring
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hP : 0 ≤ x*(x-1)/2 := by
    by_cases h : d=0
    · simp [x,h]
    · have h' : (1 : ℚ) ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ d by omega)
      exact div_nonneg (mul_nonneg hx (sub_nonneg.mpr h')) (by norm_num)
  have hQ : 0 ≤ x*(x-1)*(x-2)/6 := by
    by_cases h : d=0
    · simp [x,h]
    by_cases hh : d=1
    · simp [x,hh]
    have h' : (2 : ℚ) ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ d by omega)
    exact div_nonneg (mul_nonneg (mul_nonneg hx (by linarith)) (sub_nonneg.mpr h')) (by norm_num)
  rw [he,momentJ_newton]
  positivity

def forwardQuartic (c₀ c₁ c₂ c₃ c₄ y : ℚ) : ℚ :=
  c₀ + c₁*y + c₂*y^2 + c₃*y^3 + c₄*y^4

def forwardQuarticDeriv (c₁ c₂ c₃ c₄ y : ℚ) : ℚ :=
  c₁+2*c₂*y+3*c₃*y^2+4*c₄*y^3

/-- A quartic in the reflected coordinate y=p₊-p is certified by
curvature and the squared tangent margin, using only algebra. -/
theorem forwardQuartic_pos {c₀ c₁ c₂ c₃ c₄ b y z : ℚ}
    (hb : 0 < b) (h₂ : b/2 ≤ c₂) (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : (forwardQuarticDeriv c₁ c₂ c₃ c₄ z)^2 <
      2*b*forwardQuartic c₀ c₁ c₂ c₃ c₄ z) :
    0 < forwardQuartic c₀ c₁ c₂ c₃ c₄ y := by
  let U := forwardQuartic c₀ c₁ c₂ c₃ c₄
  let D := forwardQuarticDeriv c₁ c₂ c₃ c₄ z
  let t := y-z
  have hRem : U y = U z + D*t + b/2*t^2 +
      ((c₂-b/2)+c₃*(y+2*z)+c₄*(y^2+2*y*z+3*z^2))*t^2 := by
    dsimp [U,D,t,forwardQuartic,forwardQuarticDeriv]
    ring
  have hRem' : 0 ≤ ((c₂-b/2)+c₃*(y+2*z)+c₄*(y^2+2*y*z+3*z^2))*t^2 :=
    mul_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr h₂) (by positivity)) (by positivity))
      (sq_nonneg _)
  have hp : 0 < U z + D*t + b/2*t^2 := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*b by positivity) hn
    change D^2 < 2*b*U z at ht
    nlinarith only [H,ht,sq_nonneg (b*t+D)]
  change 0 < U y
  rw [hRem]
  exact add_pos_of_pos_of_nonneg hp hRem'

#print axioms momentJ_pos_of_forward
#print axioms forwardQuartic_pos

end HTTrees.ForestAnalytic
