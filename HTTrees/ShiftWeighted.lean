module

public import HTTrees.ShiftTermination
public import HTTrees.ShiftUpward
public import HTTrees.PivotalSections

@[expose] public section

namespace HTTrees

theorem ordinaryShift_weight_eq {R : Type*} [AddCommMonoid R]
    (x y : ℕ) (P : Finset (Finset ℕ)) (w : Finset ℕ → R)
    (h : ∀ A∈P, moveLeft x y A∉P → w (moveLeft x y A)=w A) :
    (∑ A ∈ ordinaryShift x y P,w A) = ∑ A ∈ P,w A := by
  unfold ordinaryShift UV.compression
  rw [Finset.sum_union UV.compress_disjoint,Finset.filter_image,Finset.sum_image UV.compress_injOn,
    ← Finset.sum_filter_add_sum_filter_not (p:=fun A => moveLeft x y A∈P) P w]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  exact h A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2

theorem shiftedFaces_powerset_range (m : ℕ) : ShiftedFaces (Finset.range m).powerset := by
  intro A hA x y hxy hy _
  have hsub := Finset.mem_powerset.mp hA
  exact Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_range.mpr (hxy.trans (Finset.mem_range.mp (hsub hy))), (Finset.erase_subset _ _).trans hsub⟩)

theorem ordinaryShift_fixed_layer {x y : ℕ} (hxy : x<y) {P : Finset (Finset ℕ)} {i : ℕ}
    (h : ShiftedFaces (rankLayer P i)) :
    rankLayer (ordinaryShift x y P) i = rankLayer P i := by
  rw [ordinaryShift_rankLayer]
  exact ordinaryShift_eq_of_closed (fun A hA hy hx => h A hA hxy hy hx)

/-- In an upward family, freezing all non-uniform layers permits ordinary
shifting without loss of mass or the two-intersection condition. -/
theorem exists_weight_preserving_shifted_upward {m : ℕ} {P : Finset (Finset ℕ)}
    (layers : Finset ℕ) (w : Finset ℕ → ℚ)
    (hbox : P ⊆ (Finset.range m).powerset)
    (hup : UpwardIn (Finset.range m) P) (hP : TwoIntersecting P)
    (hfixed : ∀ i∈layers, ShiftedFaces (rankLayer P i))
    (hw : ∀ A B : Finset ℕ, A⊆Finset.range m → B⊆Finset.range m →
      A.card=B.card → A.card∉layers → w A=w B) :
    ∃ Q : Finset (Finset ℕ), Q ⊆ (Finset.range m).powerset ∧
      UpwardIn (Finset.range m) Q ∧ ShiftedFaces Q ∧ TwoIntersecting Q ∧
      (∀ i∈layers, rankLayer Q i=rankLayer P i) ∧
      (∑ A ∈ Q,w A) = ∑ A ∈ P,w A := by
  classical
  induction he : familyLeftWeight P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases h : ShiftedFaces P
    · exact ⟨P,hbox,hup,h,hP,fun _ _ => rfl,rfl⟩
    unfold ShiftedFaces at h
    push_neg at h
    obtain ⟨A,hA,x,y,hxy,hy,hx,hnew⟩ := h
    let P' := ordinaryShift x y P
    have hlt : familyLeftWeight P' < n := by
      rw [← he]
      exact familyLeftWeight_shift_lt hxy hA hy hx hnew
    have hY : y∈Finset.range m := Finset.mem_powerset.mp (hbox hA) hy
    have hX : x∈Finset.range m := Finset.mem_range.mpr (hxy.trans (Finset.mem_range.mp hY))
    have hbox' : P' ⊆ (Finset.range m).powerset :=
      ordinaryShift_subfamily hxy (shiftedFaces_powerset_range m) hbox
    have hfix (i : ℕ) (hi : i∈layers) : rankLayer P' i=rankLayer P i :=
      ordinaryShift_fixed_layer hxy (hfixed i hi)
    have hsum : (∑ A ∈ P',w A) = ∑ A ∈ P,w A := by
      apply ordinaryShift_weight_eq
      intro B hB hn
      have hh : B.card∉layers := by
        intro hBl
        have hBb : B∈rankLayer P B.card := Finset.mem_filter.mpr ⟨hB,rfl⟩
        rw [← hfix _ hBl] at hBb
        have hB' := (Finset.mem_filter.mp hBb).1
        rcases mem_ordinaryShift.mp hB' with ⟨_,hm⟩ | ⟨hnB,_⟩
        · exact hn hm
        · exact hnB hB
      have hBbox := Finset.mem_powerset.mp (hbox hB)
      have hmB : moveLeft x y B ⊆ Finset.range m := by
        rw [moveLeft_eq]
        split
        · exact Finset.insert_subset_iff.mpr ⟨hX,(Finset.erase_subset _ _).trans hBbox⟩
        · exact hBbox
      exact (hw B _ hBbox hmB (card_moveLeft x y B).symm hh).symm
    obtain ⟨Q,hQ,hQu,hQs,hQi,hQf,hQw⟩ := ih _ hlt hbox'
      (ordinaryShift_upwardIn (Nat.ne_of_lt hxy) hX hY hup) (ordinaryShift_cross hP)
      (fun i hi => (hfix i hi).symm ▸ hfixed i hi) rfl
    exact ⟨Q,hQ,hQu,hQs,hQi,fun i hi => (hQf i hi).trans (hfix i hi),hQw.trans hsum⟩

#print axioms exists_weight_preserving_shifted_upward

end HTTrees
