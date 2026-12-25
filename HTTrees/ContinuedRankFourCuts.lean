module

public import HTTrees.RefinedContinuedCut

@[expose] public section

namespace HTTrees

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem continuedBadCount_rank3_small_cut : continuedBadCount (n:=6) 3 2 (1/3)=0 := by
  decide +kernel

theorem continuedBadCount_rank3_below_third {s : ℚ} (hs : s≤1/3) :
    continuedBadCount (n:=6) 3 2 s=0 := by
  have K := continuedBadCount_mono (n:=6) (k:=3) (I:=2) hs
  rw [continuedBadCount_rank3_small_cut] at K
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem continuedBadCount_rank2_cut_just_before_one : continuedBadCount (n:=6) 2 2 (63/64)=0 := by
  decide +kernel

theorem continuedBadCount_rank2_below_one {s : ℚ} (hs : s<1) :
    continuedBadCount (n:=6) 2 2 s=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨hl,hr⟩ := mem_filter.mp hA
  obtain ⟨hC,hcut⟩ := mem_continuedHeadLayer.mp hl
  obtain ⟨l,hl',hf,ht⟩ := exists_last_failure_of_card_lt (show A.card<6 by omega)
  rw [continuedHead_on_grid hl' hf ht] at hcut
  have hnum : ((faceCode (toNatFace A) l+1)*2^(6-l) : ℕ)<64 := by
    have H := hcut.trans_lt hs
    norm_num at H
    exact_mod_cast ((div_lt_iff₀ (by norm_num : (0:ℚ)<64)).mp H)
  have he : continuedHead A≤63/64 := by
    rw [continuedHead_on_grid hl' hf ht]
    norm_num
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<64)).mpr
    exact_mod_cast (show (faceCode (toNatFace A) l+1)*2^(6-l)≤63 by omega)
  have E := Finset.card_eq_zero.mp continuedBadCount_rank2_cut_just_before_one
  exact Finset.eq_empty_iff_forall_notMem.mp E A
    (mem_filter.mpr ⟨mem_continuedHeadLayer.mpr ⟨hC,he⟩,hr⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem continuedBadCount_rank3_cut_just_before_half : continuedBadCount (n:=6) 3 2 (31/64)=0 := by
  decide +kernel

theorem continuedBadCount_rank3_below_half {s : ℚ} (hs : s<1/2) :
    continuedBadCount (n:=6) 3 2 s=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨hl,hr⟩ := mem_filter.mp hA
  obtain ⟨hC,hcut⟩ := mem_continuedHeadLayer.mp hl
  obtain ⟨l,hl',hf,ht⟩ := exists_last_failure_of_card_lt (show A.card<6 by omega)
  rw [continuedHead_on_grid hl' hf ht] at hcut
  have hnum : ((faceCode (toNatFace A) l+1)*2^(6-l) : ℕ)<32 := by
    have H := hcut.trans_lt hs
    norm_num at H
    have R : ((((faceCode (toNatFace A) l+1)*2^(6-l) : ℕ) : ℚ))<32 := by linarith
    exact_mod_cast R
  have he : continuedHead A≤31/64 := by
    rw [continuedHead_on_grid hl' hf ht]
    norm_num
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<64)).mpr
    exact_mod_cast (show (faceCode (toNatFace A) l+1)*2^(6-l)≤31 by omega)
  have E := Finset.card_eq_zero.mp continuedBadCount_rank3_cut_just_before_half
  exact Finset.eq_empty_iff_forall_notMem.mp E A
    (mem_filter.mpr ⟨mem_continuedHeadLayer.mpr ⟨hC,he⟩,hr⟩)

#print axioms continuedBadCount_rank2_below_one
#print axioms continuedBadCount_rank3_below_third
#print axioms continuedBadCount_rank3_below_half

end HTTrees
