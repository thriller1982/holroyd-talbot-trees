module

public import HTTrees.TreeInitialPairGridScalars
public import HTTrees.TreeInitialPairGridTransfer

@[expose] public section

namespace HTTrees.Exterior

/-- P6 and P7, keeping the sharper delta through the F1 cancellation. -/
theorem pair_grid_first_algebra (z : PairPoint) {a l l₂ w h m X Y u v : ℚ}
    (a0 : 362/1000≤a) (a1 : a≤pairA z)
    (hu0 : 0≤u) (hu1 : u≤1) (l0 : pairL0 z≤l) (l1 : l≤pairLu z)
    (l2 : l₂≤(388/1000)*l)
    (wh : w≤pairJ z+(pairJ z-l)*u+pairEps)
    (hh : h≤l+(l-l₂)*u)
    (XX : X≤max (a+pairJ z-2*l+(253/1000)*(pairJ z+pairB z-pairC z)-(l-l₂)) (41/100-h+l))
    (YY : Y≤max (a-pairJ z+pairDelta z) (h+l₂)) :
    w+Y≤max (pairD false u z) (pairD true u z) ∧
    (m≤1-a-pairJ z+l-pairD0 z*v+pairEps →
      m+h+X≤max (pairF false u v z) (pairF true u v z)+pairEps) := by
  have E := mul_le_mul_of_nonneg_right l0 hu0
  have E₂ : (612/1000)*pairL0 z≤l-l₂ := by linarith only [l0,l2]
  have D₂ := mul_le_mul_of_nonneg_left l1 (by norm_num : (0:ℚ)≤388/1000)
  have D₃ := mul_le_mul_of_nonneg_right (l2.trans D₂) (sub_nonneg.mpr hu1)
  have DY := le_max_iff.mp YY
  have DX := le_max_iff.mp XX
  refine ⟨?_,?_⟩
  · rcases DY with Y1|Y2
    · apply (show w+Y≤pairD false u z by unfold pairD; norm_num only [Bool.false_eq_true,ite_false]; linarith only [wh,Y1,E,a1]).trans (le_max_left _ _)
    · apply (show w+Y≤pairD true u z from by
        unfold pairD pairLu at *
        simp only [ite_true]
        linarith only [wh,hh,Y2,l1,D₃]).trans (le_max_right _ _)
  · intro hm
    rcases DX with X1|X2
    · have R := mul_le_mul_of_nonneg_right E₂ (sub_nonneg.mpr hu1)
      have V : m+h+X≤pairF false u v z+pairEps := by
        simp only [pairF,Bool.false_eq_true,ite_false]
        linarith only [R,hm,hh,X1]
      exact V.trans (add_le_add_left (le_max_left _ _) _)
    · have V : m+h+X≤pairF true u v z+pairEps := by
        simp only [pairF,ite_true]
        linarith only [a0,l1,hm,X2]
      exact V.trans (add_le_add_left (le_max_right _ _) _)

theorem pair_grid_last_algebra (z : PairPoint) {a a₃ l l₂ h m X u v : ℚ}
    (a1 : a≤pairA z) (a3 : (76/100)*a-147/1000≤a₃)
    (hu0 : 0≤u) (v0 : 0≤v) (v1 : v≤1) (l0 : pairL0 z≤l) (l1 : l≤pairLu z)
    (l2u : l₂≤(388/1000)*l) (l2l : (76/100)*l-(147/1000)*pairJ z≤l₂)
    (hh : h≤2*l-l₂+(pairJ z-2*l+l₂)*u)
    (hm : m≤(a-a₃-l+l₂)*(1-v)+pairEps)
    (XX : X≤max (a+pairJ z-2*l+pairDelta z) (41/100-h+l)) :
    m+h+X≤max (pairFlast false u v z) (pairFlast true u v z)+pairEps := by
  have E1 : a-a₃≤(24/100)*pairA z+147/1000 := by linarith only [a1,a3]
  have E2 : pairJ z-2*l+l₂≤pairJ z-(1612/1000)*pairL0 z := by linarith only [l0,l2u]
  have E3 : l-l₂≤(24/100)*pairLu z+(147/1000)*pairJ z := by linarith only [l1,l2l]
  have E4 : (612/1000)*pairL0 z≤l-l₂ := by linarith only [l0,l2u]
  have H1 := mul_le_mul_of_nonneg_right E1 (sub_nonneg.mpr v1)
  have H2 := mul_le_mul_of_nonneg_right E2 hu0
  have H3 := mul_le_mul_of_nonneg_right E3 v0
  have H4 := mul_le_mul_of_nonneg_right E4 (sub_nonneg.mpr v1)
  rcases le_max_iff.mp XX with X1|X2
  · have V : m+h+X≤pairFlast false u v z+pairEps := by
      simp only [pairFlast,Bool.false_eq_true,ite_false]
      linarith only [H1,H2,H3,hh,hm,X1,a1,l0]
    exact V.trans (add_le_add_left (le_max_left _ _) _)
  · have V : m+h+X≤pairFlast true u v z+pairEps := by
      simp only [pairFlast,ite_true]
      linarith only [H1,H4,l1,hm,X2]
    exact V.trans (add_le_add_left (le_max_right _ _) _)

#print axioms pair_grid_first_algebra
#print axioms pair_grid_last_algebra

theorem pair_grid_finish_first {n : ℕ} (h₁ : 1≤n) (h₂ : n≤256) (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z))
    {w Y : ℚ}
    (h : w+Y≤max (pairD false (pairGridU false n) z) (pairD true (pairGridU false n) z))
    (hm : 2 < n →
      1-pairC z < max (pairF false (pairGridU false n) (pairGridV false n) z)
        (pairF true (pairGridU false n) (pairGridV false n) z)+pairEps) :
    w+Y < 486/1000 := by
  have E : ∃ t : Bool, 0≤pairGridY n t z := by
    by_cases small : n≤2
    · exact ⟨false,by simp [pairGridY,small]⟩
    · have X := hm (lt_of_not_ge small)
      rw [← sub_lt_iff_lt_add,lt_max_iff] at X
      rcases X with L|R
      · exact ⟨false,by simp only [pairGridY,small,ite_false]; linarith only [L]⟩
      · exact ⟨true,by simp only [pairGridY,small,ite_false]; linarith only [R]⟩
  obtain ⟨t,ht⟩ := E
  have L := pair_grid_bound h₁ h₂ t false z hC hB hJ hU ht
  have R := pair_grid_bound h₁ h₂ t true z hC hB hJ hU ht
  have cap (d : Bool) : pairGridTarget t d≤486/1000 := by cases t <;> cases d <;> norm_num [pairGridTarget]
  exact h.trans_lt (max_lt (L.trans_le (cap false)) (R.trans_le (cap true)))

theorem pair_grid_finish_last {n : ℕ} (h₁ : 1≤n) (h₂ : n≤256) (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z))
    (hm : 1-pairC z < max (pairFlast false (pairGridU true n) (pairGridV true n) z)
      (pairFlast true (pairGridU true n) (pairGridV true n) z)+pairEps) : False := by
  obtain ⟨E,F⟩ := pair_grid_last_bound h₁ h₂ z hC hB hJ hU
  rw [← sub_lt_iff_lt_add,lt_max_iff] at hm
  rcases hm with hm|hm <;> norm_num [pairEps] at hm <;> linarith

#print axioms pair_grid_finish_first
#print axioms pair_grid_finish_last

end HTTrees.Exterior
