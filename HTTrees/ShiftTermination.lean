module

public import HTTrees.OrdinaryShift
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HTTrees

def leftWeight (A : Finset ℕ) : ℕ := ∑ x ∈ A,x

def familyLeftWeight (P : Finset (Finset ℕ)) : ℕ := ∑ A ∈ P,leftWeight A

theorem leftWeight_moveLeft_lt {x y : ℕ} {A : Finset ℕ} (hxy : x<y)
    (hy : y∈A) (hx : x∉A) : leftWeight (moveLeft x y A) < leftWeight A := by
  rw [moveLeft_eq,ite_eq_left ⟨hy,hx⟩]
  unfold leftWeight
  rw [Finset.sum_insert (by simp [hx])]
  have H := Finset.sum_erase_add A id hy
  exact (by dsimp at H; omega)

theorem leftWeight_moveLeft_le {x y : ℕ} (hxy : x<y) (A : Finset ℕ) :
    leftWeight (moveLeft x y A) ≤ leftWeight A := by
  by_cases h : y∈A ∧ x∉A
  · exact (leftWeight_moveLeft_lt hxy h.1 h.2).le
  · rw [moveLeft_eq,ite_eq_right h]

private theorem ordinaryShift_weightDecomp (x y : ℕ) (P : Finset (Finset ℕ)) :
    familyLeftWeight (ordinaryShift x y P) =
      (∑ A ∈ P.filter (fun A => moveLeft x y A∈P),leftWeight A) +
        ∑ A ∈ P.filter (fun A => moveLeft x y A∉P),leftWeight (moveLeft x y A) := by
  unfold familyLeftWeight ordinaryShift UV.compression
  rw [Finset.sum_union UV.compress_disjoint,Finset.filter_image,Finset.sum_image UV.compress_injOn]
  rfl

theorem familyLeftWeight_shift_le {x y : ℕ} (hxy : x<y) (P : Finset (Finset ℕ)) :
    familyLeftWeight (ordinaryShift x y P) ≤ familyLeftWeight P := by
  rw [ordinaryShift_weightDecomp,familyLeftWeight,← Finset.sum_filter_add_sum_filter_not
    (p:=fun A => moveLeft x y A∈P) P leftWeight]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun A _ => leftWeight_moveLeft_le hxy A)) _

theorem familyLeftWeight_shift_lt {x y : ℕ} (hxy : x<y) {P : Finset (Finset ℕ)}
    {A : Finset ℕ} (hA : A∈P) (hy : y∈A) (hx : x∉A) (hnew : insert x (A.erase y)∉P) :
    familyLeftWeight (ordinaryShift x y P) < familyLeftWeight P := by
  rw [ordinaryShift_weightDecomp,familyLeftWeight,← Finset.sum_filter_add_sum_filter_not
    (p:=fun A => moveLeft x y A∈P) P leftWeight]
  apply Nat.add_lt_add_left
  apply Finset.sum_lt_sum (fun S _ => leftWeight_moveLeft_le hxy S)
  exact ⟨A,Finset.mem_filter.mpr ⟨hA,by rw [moveLeft_eq,ite_eq_left ⟨hy,hx⟩]; exact hnew⟩,
    leftWeight_moveLeft_lt hxy hy hx⟩

/-- Finite potential descent for two families, without enlarging either
shifted ambient family, and retaining the original sizes and ranks. -/
theorem exists_shifted_cross_pair {P Q X Y : Finset (Finset ℕ)} {t r s : ℕ}
    (hP : ShiftedFaces P) (hQ : ShiftedFaces Q) (hX : X⊆P) (hY : Y⊆Q)
    (hr : ∀ A∈X,A.card=r) (hs : ∀ B∈Y,B.card=s)
    (hcross : ∀ A∈X, ∀ B∈Y, t≤(A∩B).card) :
    ∃ U V : Finset (Finset ℕ), U⊆P ∧ V⊆Q ∧ U.card=X.card ∧ V.card=Y.card ∧
      ShiftedFaces U ∧ ShiftedFaces V ∧ (∀ A∈U,A.card=r) ∧ (∀ B∈V,B.card=s) ∧
      (∀ A∈U,∀ B∈V,t≤(A∩B).card) := by
  classical
  induction hn : familyLeftWeight X+familyLeftWeight Y using Nat.strong_induction_on generalizing X Y with
  | ind n ih =>
    by_cases hXs : ShiftedFaces X
    · by_cases hYs : ShiftedFaces Y
      · exact ⟨X,Y,hX,hY,rfl,rfl,hXs,hYs,hr,hs,hcross⟩
      · unfold ShiftedFaces at hYs
        push_neg at hYs
        obtain ⟨A,hA,x,y,hxy,hy,hx,hnew⟩ := hYs
        have hlt : familyLeftWeight (ordinaryShift x y X)+familyLeftWeight (ordinaryShift x y Y)<n := by
          rw [← ‹familyLeftWeight X + familyLeftWeight Y = n›]
          exact Nat.add_lt_add_of_le_of_lt (familyLeftWeight_shift_le hxy _) (familyLeftWeight_shift_lt hxy hA hy hx hnew)
        obtain ⟨U,V,hU,hV,hUc,hVc,hUs,hVs,hUr,hVr,hUV⟩ :=
          ih _ hlt (ordinaryShift_subfamily hxy hP hX) (ordinaryShift_subfamily hxy hQ hY)
            (fun _ h => ordinaryShift_rank_eq hr h) (fun _ h => ordinaryShift_rank_eq hs h)
            (ordinaryShift_cross hcross) rfl
        exact ⟨U,V,hU,hV,hUc.trans (card_ordinaryShift _ _ _),hVc.trans (card_ordinaryShift _ _ _),
          hUs,hVs,hUr,hVr,hUV⟩
    · unfold ShiftedFaces at hXs
      push_neg at hXs
      obtain ⟨A,hA,x,y,hxy,hy,hx,hnew⟩ := hXs
      have hlt : familyLeftWeight (ordinaryShift x y X)+familyLeftWeight (ordinaryShift x y Y)<n := by
        rw [← ‹familyLeftWeight X + familyLeftWeight Y = n›]
        exact Nat.add_lt_add_of_lt_of_le (familyLeftWeight_shift_lt hxy hA hy hx hnew) (familyLeftWeight_shift_le hxy _)
      obtain ⟨U,V,hU,hV,hUc,hVc,hUs,hVs,hUr,hVr,hUV⟩ :=
        ih _ hlt (ordinaryShift_subfamily hxy hP hX) (ordinaryShift_subfamily hxy hQ hY)
          (fun _ h => ordinaryShift_rank_eq hr h) (fun _ h => ordinaryShift_rank_eq hs h)
          (ordinaryShift_cross hcross) rfl
      exact ⟨U,V,hU,hV,hUc.trans (card_ordinaryShift _ _ _),hVc.trans (card_ordinaryShift _ _ _),
        hUs,hVs,hUr,hVr,hUV⟩

#print axioms exists_shifted_cross_pair

end HTTrees
