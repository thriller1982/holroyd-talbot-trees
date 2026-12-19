module

public import HTTrees.LexTerminalDominance
public import HTTrees.ShiftedTerminalWeights
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HTTrees

variable {n : ℕ}

def toNatFace (A : Finset (Fin n)) : Finset ℕ := A.map ⟨Fin.val,Fin.val_injective⟩

@[simp] theorem toNatFace_card (A : Finset (Fin n)) : (toNatFace A).card=A.card := Finset.card_map _

theorem toNatFace_inj : Function.Injective (toNatFace (n:=n)) := Finset.map_injective _

theorem toNatFace_subset (A : Finset (Fin n)) : toNatFace A ⊆ Finset.range n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_range.mpr i.isLt

def lowerBlock (n e : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => x.val<n-e)

theorem lowerBlock_initial (n e : ℕ) :
    ∀ x∈lowerBlock n e,∀ y,y<x → y∈lowerBlock n e := by
  intro x hx y hy
  change y.val < x.val at hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.trans (Finset.mem_filter.mp hx).2⟩

theorem toNatFace_lowerBlock (n e : ℕ) : toNatFace (lowerBlock n e) = Finset.range (n-e) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro hx
    have H := Finset.mem_range.mp hx
    refine Finset.mem_map.mpr ⟨⟨x,H.trans_le (Nat.sub_le ..)⟩,?_ ,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩

theorem toNatFace_upperBlock (n e : ℕ) :
    toNatFace (lowerBlock n e)ᶜ = highBlock n e := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.isLt,?_⟩
    intro h
    have hh := Finset.mem_range.mp h
    change i.val<n-e at hh
    exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  · intro hx
    obtain ⟨hx0,hx1⟩ := Finset.mem_sdiff.mp hx
    let i : Fin n := ⟨x,Finset.mem_range.mp hx0⟩
    exact Finset.mem_map.mpr ⟨i,Finset.mem_compl.mpr (fun h => hx1 (Finset.mem_range.mpr (Finset.mem_filter.mp h).2)),rfl⟩

theorem upperBlock_card {n e : ℕ} (he : e≤n) : ((lowerBlock n e)ᶜ).card=e := by
  rw [← toNatFace_card,toNatFace_upperBlock,highBlock,
    Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr (Nat.sub_le ..)),
    Finset.card_range,Finset.card_range]
  omega

theorem terminalBase_completion_subset_of_shifted {U : Finset (Finset (Fin n))} {k e : ℕ}
    (he : e≤n) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hs : ShiftedFaces (U.image toNatFace)) :
    boundedUpperLayer Finset.univ k (terminalBase (lowerBlock n e) U) ⊆ U := by
  intro B hB
  obtain ⟨_,hBk,A0,hA0,hA0B⟩ := mem_boundedUpperLayer.mp hB
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hA0
  obtain ⟨hAU,hAcomp⟩ := Finset.mem_filter.mp hA
  have Hcard : (toNatFace B).card=(toNatFace A).card := by simp [hBk,hU hAU]
  have hhigh : highBlock n e ⊆ toNatFace A := by
    rw [← toNatFace_upperBlock]
    exact Finset.map_subset_map.mpr hAcomp
  have hlow : toNatFace A∩Finset.range (n-e) ⊆ toNatFace B := by
    rw [← toNatFace_lowerBlock,← show toNatFace (A∩lowerBlock n e) =
      toNatFace A∩toNatFace (lowerBlock n e) by exact Finset.map_inter _ _]
    exact Finset.map_subset_map.mpr hA0B
  have H := mem_shifted_of_final_block_completion hs he (toNatFace_subset A) (toNatFace_subset B)
    (Finset.mem_image.mpr ⟨A,hAU,rfl⟩) Hcard hhigh hlow
  obtain ⟨C,hC,hEq⟩ := Finset.mem_image.mp H
  exact toNatFace_inj hEq ▸ hC

theorem lexInitial_raises_final_block_count {U Q : Finset (Finset (Fin n))} {k e : ℕ}
    (he : e≤k) (hk : k≤n) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hs : ShiftedFaces (U.image toNatFace)) (hQ : LexInitial Q k) (hc : U.card≤Q.card) :
    (U.filter fun A => (lowerBlock n e)ᶜ⊆A).card ≤ (Q.filter fun A => (lowerBlock n e)ᶜ⊆A).card := by
  apply lexInitial_terminal_count_ge (lowerBlock_initial n e) _ hk hU hQ hc
    (terminalBase_completion_subset_of_shifted (he.trans hk) hU hs)
  rwa [upperBlock_card (he.trans hk)]

noncomputable def terminalMass (k : ℕ) (h : ℕ → ℚ) (U : Finset (Finset (Fin n))) : ℚ :=
  ∑ A ∈ U,∑ e ∈ Finset.range (k+1),if (lowerBlock n e)ᶜ⊆A then h e else 0

/-- The weighted, layer-cake form of the final-block comparison. -/
theorem lexInitial_terminalMass_ge {U Q : Finset (Finset (Fin n))} {k : ℕ}
    (hk : k≤n) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hs : ShiftedFaces (U.image toNatFace)) (hQ : LexInitial Q k) (hc : U.card≤Q.card)
    (h : ℕ → ℚ) (hn : ∀ i≤k,0≤h i) : terminalMass k h U ≤ terminalMass k h Q := by
  unfold terminalMass
  rw [Finset.sum_comm (s:=U),Finset.sum_comm (s:=Q)]
  apply Finset.sum_le_sum
  intro e he
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have he' : e≤k := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast lexInitial_raises_final_block_count he' hk hU hs hQ hc) (hn e he')

#print axioms lexInitial_terminalMass_ge

end HTTrees
