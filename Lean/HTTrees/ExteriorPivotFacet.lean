module

public import HTTrees.ExteriorPivotPrefix
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace HTTrees.Exterior

variable {L : Type*} [Field L]

/-- Short initial faces can be extended at their first missing coordinate
if the projected contraction is exact in that degree at each prefix. -/
theorem exterior_pivot_extend_from_exact_prefix {n d : ℕ} (hd : d≤n)
    (U : ℕ → Submodule L (E L (Fin n)))
    (hs : ∀ i≤n, MonomialSupportOn ((finHead n i)ᶜ) (U i))
    (hstep : ∀ i, ∀ hi : i<n, U (i+1)=(U i).map (coordinate L ⟨i,hi⟩))
    (hproj : ∀ i k w, w∈U i → projectDegree L k w∈U i)
    (hex : ∀ i, ∀ hi : i<n, ∀ k, i+k<d → ∀ w∈U i,
      projectDegree L k w=w → coordinate L ⟨i,hi⟩ w=0 → w∈U (i+1))
    {s : Finset (Fin n)} (hmem : s∈pivots (lexWeight (Fin n)) (U 0)) (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight (Fin n)) (U 0) := by
  have hn : (sᶜ : Finset (Fin n)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  let x := (sᶜ : Finset (Fin n)).min' hn
  let i := x.val
  have hxC : x∈sᶜ := Finset.min'_mem _ _
  have hx := Finset.mem_compl.mp hxC
  have hi : i<n := x.isLt
  have hprefix : finHead n i⊆s := by
    intro y hy
    by_contra hn
    have H := Finset.min'_le (sᶜ : Finset (Fin n)) y (Finset.mem_compl.mpr hn)
    exact (not_lt_of_ge H) (mem_finHead.mp hy)
  let t := s \ finHead n i
  have ht : t∈pivots (lexWeight (Fin n)) (U i) :=
    (exterior_pivot_prefix_iff U hs hstep i hi.le s hprefix).mp hmem
  have htx : x∉t := fun h => hx (Finset.mem_sdiff.mp h).1
  have hc : (finHead n i).card=i := by
    rw [finHead,Fin.card_filter_val_lt,min_eq_right hi.le]
  have HE : i+t.card=s.card := by
    have H := Finset.card_sdiff_add_card_eq_card hprefix
    dsimp only [t]
    rw [hc] at H
    omega
  have hmin (v : Fin n) (hv : v∈(finHead n i)ᶜ) : x≤v := by
    have h := Finset.mem_compl.mp hv
    rw [mem_finHead] at h
    exact Nat.le_of_not_gt h
  have hu : insert x t∈pivots (lexWeight (Fin n)) (U i) :=
    lex_pivot_extend_of_exact_grade (hs i hi.le) hmin (hproj i) ht htx (by
      intro w hw hpr hzero
      have E := hex i hi t.card (by omega) w hw hpr hzero
      rwa [hstep i hi] at E)
  have hp : finHead n i⊆insert x s := fun y hy => Finset.mem_insert_of_mem (hprefix hy)
  refine ⟨x,hx,(exterior_pivot_prefix_iff U hs hstep i hi.le _ hp).mpr ?_⟩
  have E : insert x s \ finHead n i = insert x t := by
    ext y
    simp only [t,Finset.mem_sdiff,Finset.mem_insert]
    by_cases h : y=x
    · subst y
      simp [i]
    · simp [h]
  rwa [E]

#print axioms exterior_pivot_extend_from_exact_prefix

end HTTrees.Exterior
