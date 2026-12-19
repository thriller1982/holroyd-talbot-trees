module

public import HTTrees.TreeJ7Feasible

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation

def j7XWeight : Fin 4→Weight := ![j7f₀,j7f₁,j7f₂,j7f₃]
def j7WWeight : Fin 4→Weight :=
  ![crossWeight j7f₃,crossWeight j7f₂,crossWeight j7f₁,crossWeight j7f₀]

/-- Monotone envelopes transport actual cuts to every dyadic box
containing them, including the full-cut upper endpoint. -/
theorem j7_box_from_cuts (b : Weight→ℕ→ℚ)
    (X W : Fin 4→ℚ→ℚ) (N : ℚ→ℚ)
    (mX : ∀ j, Monotone (X j)) (mW : ∀ j, Monotone (W j)) (mN : Monotone N)
    (bX : ∀ (j : Fin 4) (i : ℕ), i≤4096 → X j ((i:ℚ)/4096)≤b (j7XWeight j) i)
    (bW : ∀ (j : Fin 4) (i : ℕ), i≤4096 → W j ((i:ℚ)/4096)≤b (j7WWeight j) i)
    (bN : ∀ (i : ℕ), i≤4096 → N ((i:ℚ)/4096)≤b wtT i)
    (clampX : ∀ j i, b (j7XWeight j) (min i 4096)=b (j7XWeight j) i)
    (clampN : ∀ i, b wtT (min i 4096)=b wtT i)
    (c x w : Fin 4→ℚ) (ht : ∀ j, 0≤c j ∧ c j≤1)
    (a g₁ Y Θ : ℚ)
    (x₀ : x 0≤X 0 (c 0)+2/1000000)
    (x₁ : x 1≤X 1 (c 1)) (x₂ : x 2≤X 2 (c 2)) (x₃ : x 3≤X 3 (c 3))
    (w₀ : w 0≤W 0 (1-c 0)+2/1000000)
    (w₁ : w 1≤W 1 (1-c 1)) (w₂ : w 2≤W 2 (1-c 2)) (w₃ : w 3≤W 3 (1-c 3))
    (nw : g₁*a≤N (c 0)+2/1000000)
    (total : max Θ Y≤x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3)
    (degree : x 0+x 1+w 2+w 3≤41/100) :
    ∀ B : GridBox (Fin 4), (B.asBox 4096).Contains c → J7BoxBounds B b x a g₁ Y Θ := by
  intro B HB
  have Bc (j : Fin 4) : ((B j).1:ℚ)/4096≤c j ∧ c j≤((B j).2:ℚ)/4096 := HB j
  have Xcap (j : Fin 4) : c j≤((min (B j).2 4096:ℕ):ℚ)/4096 := by
    by_cases I : (B j).2≤4096
    · simpa only [min_eq_left I] using (Bc j).2
    · rw [min_eq_right (by omega)]
      simpa using (ht j).2
  have Wbd (j : Fin 4) : (B j).1≤4096 := by
    have H := (Bc j).1.trans (ht j).2
    exact_mod_cast (show (((B j).1:ℕ):ℚ)≤4096 by linarith)
  have Wcap (j : Fin 4) : 1-c j≤((4096-(B j).1:ℕ):ℚ)/4096 := by
    rw [Nat.cast_sub (Wbd j)]
    linarith only [(Bc j).1]
  have XC (j : Fin 4) : X j (c j)≤b (j7XWeight j) (B j).2 :=
    ((mX j (Xcap j)).trans (bX j _ (min_le_right _ _))).trans_eq (clampX j _)
  have WC (j : Fin 4) : W j (1-c j)≤b (j7WWeight j) (4096-(B j).1) :=
    (mW j (Wcap j)).trans (bW j _ (Nat.sub_le ..))
  have NC := ((mN (Xcap 0)).trans (bN _ (min_le_right _ _))).trans_eq (clampN _)
  refine ⟨?_,x₁.trans (XC 1),x₂.trans (XC 2),x₃.trans (XC 3),?_,?_,?_⟩
  · have H := XC 0
    change X 0 (c 0)≤b j7f₀ (B 0).2 at H
    linarith only [x₀,H]
  · linarith only [nw,NC]
  · have H0 := WC 0
    have H1 := WC 1
    have H2 := WC 2
    have H3 := WC 3
    change _≤b (crossWeight j7f₃) (4096-(B 0).1) at H0
    change _≤b (crossWeight j7f₂) (4096-(B 1).1) at H1
    change _≤b (crossWeight j7f₁) (4096-(B 2).1) at H2
    change _≤b (crossWeight j7f₀) (4096-(B 3).1) at H3
    linarith only [total,w₀,w₁,w₂,w₃,H0,H1,H2,H3]
  · have H0 := WC 0
    have H1 := WC 1
    change _≤b (crossWeight j7f₃) (4096-(B 0).1) at H0
    change _≤b (crossWeight j7f₂) (4096-(B 1).1) at H1
    have T : Θ≤x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3 := (le_max_left _ _).trans total
    linarith only [T,w₀,w₁,H0,H1,degree]

#print axioms j7_box_from_cuts

end HTTrees.Exterior
