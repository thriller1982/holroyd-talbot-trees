module

public import HTTrees.CubicMomentCertificate

@[expose] public section

namespace HTTrees.ForestAnalytic

/-- An affine expression nonnegative at the rectangle times triangle
vertices is nonnegative throughout that parameter domain. -/
theorem affine_rectangle_triangle_nonneg
    (c₀ ca cs ci cj a s i j : ℚ)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ 9)
    (hcorners : ∀ a' ∈ ({0,2} : Finset ℚ), ∀ s' ∈ ({-6,6} : Finset ℚ),
      ∀ p ∈ ({(0,0),(9,0),(0,9)} : Finset (ℚ × ℚ)),
        0 ≤ c₀ + ca*a' + cs*s' + ci*p.1 + cj*p.2) :
    0 ≤ c₀ + ca*a + cs*s + ci*i + cj*j := by
  let F (a s i j : ℚ) := c₀ + ca*a + cs*s + ci*i + cj*j
  have htri : 0 ≤ 9-i-j := by linarith
  have hsLo : 0 ≤ s+6 := by linarith
  have hsHi : 0 ≤ 6-s := by linarith
  have haHi : 0 ≤ 2-a := by linarith
  have ht (a' : ℚ) (ha' : a' ∈ ({0,2} : Finset ℚ))
      (s' : ℚ) (hs' : s' ∈ ({-6,6} : Finset ℚ)) :
      0 ≤ F a' s' i j := by
    have H₀ : 0 ≤ F a' s' 0 0 := hcorners a' ha' s' hs' (0,0) (by simp)
    have H₁ : 0 ≤ F a' s' 9 0 := hcorners a' ha' s' hs' (9,0) (by simp)
    have H₂ : 0 ≤ F a' s' 0 9 := hcorners a' ha' s' hs' (0,9) (by simp)
    have he : F a' s' i j =
      ((9-i-j)/9)*F a' s' 0 0 + (i/9)*F a' s' 9 0 + (j/9)*F a' s' 0 9 := by
      dsimp [F]
      ring
    rw [he]
    positivity
  have hline (a' : ℚ) (ha' : a' ∈ ({0,2} : Finset ℚ)) : 0 ≤ F a' s i j := by
    have H₀ := ht a' ha' (-6) (by simp)
    have H₁ := ht a' ha' 6 (by simp)
    have he : F a' s i j = ((6-s)/12)*F a' (-6) i j + ((s+6)/12)*F a' 6 i j := by
      dsimp [F]
      ring
    rw [he]
    positivity
  have H₀ := hline 0 (by simp)
  have H₁ := hline 2 (by simp)
  change 0 ≤ F a s i j
  have he : F a s i j = ((2-a)/2)*F 0 s i j + (a/2)*F 2 s i j := by
    dsimp [F]
    ring
  rw [he]
  positivity

#print axioms affine_rectangle_triangle_nonneg

end HTTrees.ForestAnalytic
