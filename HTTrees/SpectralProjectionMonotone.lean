module

public import HTTrees.IntervalFaces
public import HTTrees.SpectralJohnsonCounting

@[expose] public section

namespace HTTrees

open scoped BigOperators

def linkOn (P : Finset (Finset ℕ)) (m r : ℕ) :=
  ((Finset.range m).powersetCard r).filter (fun A=>insert m A∈P)

def deletionOn (P : Finset (Finset ℕ)) (m r : ℕ) :=
  ((Finset.range m).powersetCard r).filter (·∈P)

/-- Count the last-point swaps from each link member to each deletion member.
Every link member has m−r targets; each deletion member receives at most r+1. -/
theorem linkOn_swap_count {P : Finset (Finset ℕ)} (hP : ShiftedFaces P) (m r : ℕ) :
    ((linkOn P m r).card:ℚ)*((m-r:ℕ):ℚ)  ≤ 
      ((r+1:ℕ):ℚ)*(deletionOn P m (r+1)).card := by
  let U := Finset.range m
  let f (B : Finset ℕ) : ℚ := if B∈P then 1 else 0
  have E := sum_insert_lift_inside U r f
  have G : liftSlice (r+1) f U=((deletionOn P m (r+1)).card:ℚ) := by
    unfold liftSlice f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [G] at E
  have H (A : Finset ℕ) (hA : A∈U.powersetCard r) :
      (if insert m A∈P then ((m-r:ℕ):ℚ) else 0) ≤ ∑ z∈U\A, f (insert z A) := by
    obtain ⟨hU,hc⟩ := Finset.mem_powersetCard.mp hA
    by_cases h : insert m A∈P
    · have hnot : m∉A := fun e=>Nat.lt_irrefl _ (Finset.mem_range.mp (hU e))
      rw [ite_eq_left h]
      have J (z : ℕ) (hz : z∈U\A) : f (insert z A)=1 := by
        obtain ⟨hzR,hzA⟩ := Finset.mem_sdiff.mp hz
        have hzm := Finset.mem_range.mp hzR
        have hn : z∉insert m A := by simp [Nat.ne_of_lt hzm,hzA]
        have W := hP (insert m A) h hzm (Finset.mem_insert_self _ _) hn
        rw [Finset.erase_insert hnot] at W
        exact ite_eq_left W
      rw [Finset.sum_congr rfl J,Finset.sum_const,nsmul_eq_mul,mul_one,
        Finset.card_sdiff_of_subset hU,hc]
      simp [U]
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun z _=>by unfold f; split <;> norm_num
  have B := Finset.sum_le_sum H
  rw [E,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at B
  exact B

/-- The uniform density conditional on containing the final vertex is no larger
than the unconditional density for a shifted family. -/
theorem linkOn_density_le {P : Finset (Finset ℕ)} (hP : ShiftedFaces P) {m r : ℕ} (hr : r < m) :
    ((linkOn P m r).card:ℚ)/m.choose r  ≤ 
      ((deletionOn P (m+1) (r+1)).card:ℚ)/(m+1).choose (r+1) := by
  let l := (linkOn P m r).card
  let c := (deletionOn P m (r+1)).card
  have C : (deletionOn P (m+1) (r+1)).card=c+l := by
    have D := Finset.powersetCard_succ_insert (s:=Finset.range m) (x:=m) (by simp) (n:=r)
    unfold deletionOn
    rw [Finset.range_add_one,D,Finset.filter_union,Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.filter_image,Finset.card_image_of_injOn]
      · rfl
      · intro A hA B hB E
        have hA' := Finset.mem_filter.mp hA
        have hB' := Finset.mem_filter.mp hB
        have ha := (Finset.mem_powersetCard.mp hA'.1).1
        have hb := (Finset.mem_powersetCard.mp hB'.1).1
        have HA : m∉A := fun e=>Nat.lt_irrefl _ (Finset.mem_range.mp (ha e))
        have HB : m∉B := fun e=>Nat.lt_irrefl _ (Finset.mem_range.mp (hb e))
        exact (Finset.erase_insert HA).symm.trans ((congrArg (fun S : Finset ℕ=>S.erase m) E).trans (Finset.erase_insert HB))
    · apply Finset.disjoint_left.mpr
      intro A hA hB
      obtain ⟨B,hB',rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      have ha := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
      exact Nat.lt_irrefl _ (Finset.mem_range.mp (ha (Finset.mem_insert_self _ _)))
  rw [C,Nat.cast_add]
  have P₁ : (0:ℚ)<m.choose r := by exact_mod_cast Nat.choose_pos hr.le
  have P₂ : (0:ℚ)<(m+1).choose (r+1) := by exact_mod_cast Nat.choose_pos (show r+1 ≤ m+1 by omega)
  change (l:ℚ)/(m.choose r:ℚ)  ≤  ((c:ℚ)+l)/((m+1).choose (r+1):ℚ)
  apply (div_le_div_iff₀ P₁ P₂).mpr
  rw [Nat.choose_succ_succ]
  push_cast
  have E := linkOn_swap_count hP m r
  have D := congrArg (fun x : ℕ=>(x:ℚ)) (Nat.choose_succ_right_eq m r)
  push_cast at D
  have R : (0:ℚ)<(r:ℚ)+1 := by positivity
  apply le_of_mul_le_mul_right _ R
  · push_cast at E
    have H := mul_le_mul_of_nonneg_right E P₁.le
    change (l:ℚ)*(↑(m-r):ℚ)*↑(m.choose r) ≤ _ at H
    nlinarith only [H, congrArg ((l:ℚ)*·) D]

#print axioms linkOn_swap_count
#print axioms linkOn_density_le
end HTTrees
