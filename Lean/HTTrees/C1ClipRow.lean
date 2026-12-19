module

public import HTTrees.C1GridAdjustment
public import HTTrees.C1C13Transfer

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

def c1RowDeltaMax (n i : ℕ) : ℚ :=
  (1/2-c1RowBottom i)/(1-c1Rho)-(if n=160 then 0 else (53/100)/(n : ℚ))

def c1RowMLow (n i : ℕ) : ℚ :=
  (c1RowBottom i+(1-c1RowRHigh n)*c1RowDeltaMin n i)/2

def c1RowMHigh (n i : ℕ) : ℚ :=
  (c1RowTop i+(1-c1RowRLow n)*c1RowDeltaMax n i)/2

def c1RowMult (n i : ℕ) : ℕ :=
  if 1<c1RowDeltaMin n i*(2+1/c1ReplayRoot n 1 0) then 1 else 2

def c1RowCase (n i b : ℕ) : C1ReplayCase :=
  let H := c1RowLocalH n (c1RowMult n i) b
  let E := c1RowLocalE n (c1RowMult n i) b
  ⟨H,E,max 1 (E/c1RowRLow n)⟩

def c1RowSupportCase (n : ℕ) : C1ReplayCase :=
  ⟨c1ReplayRoot n 1 2,min (c1ReplayRoot n 2 2) (c1RowRHigh n),1⟩

def c1RowClasses (n i : ℕ) : Array C1ReplayCase :=
  ((List.range 15).map (c1RowCase n i)).toArray.push (c1RowSupportCase n)

theorem c1RowClasses_core (n i : ℕ) {b : ℕ} (hb : b<15) :
    (c1RowClasses n i)[b]! =(c1RowCase n i b) := by
  unfold c1RowClasses
  have K : (((List.range 15).map (c1RowCase n i)).toArray).size=15 := by simp
  rw [getElem!_pos,Array.getElem_push_lt]
  · rw [List.getElem_toArray,List.getElem_map,List.getElem_range]
  · rwa [K]
  · simpa [K] using Nat.lt_succ_of_lt hb

theorem c1RowClasses_support (n i : ℕ) :
    (c1RowClasses n i)[15]! =c1RowSupportCase n := by
  let A := ((List.range 15).map (c1RowCase n i)).toArray
  have K : A.size=15 := by simp [A]
  change (A.push (c1RowSupportCase n))[15]! = _
  rw [← K,getElem!_pos,Array.getElem_push_eq]
  simp

theorem c1RowMult_le (n i : ℕ) : c1RowMult n i≤2 := by unfold c1RowMult; split <;> decide

theorem c1RowDelta_max {r i : ℕ} {t : ℚ} (ht : c1RowBottom i≤t) :
    c1Delta r t≤c1RowDeltaMax (min r 160) i := by
  have E := div_le_div_of_nonneg_right (sub_le_sub_left ht (1/2 : ℚ))
    (show 0≤1-c1Rho by norm_num [c1Rho])
  unfold c1Delta c1RowDeltaMax
  by_cases h : 160≤r
  · rw [min_eq_right h,if_pos rfl]
    linarith only [E,show 0≤(53/100 : ℚ)/r by positivity]
  · have R : r≠160 := by omega
    rw [min_eq_left (by omega),if_neg R]
    exact sub_le_sub_right E _

theorem c1RowM_bracket {r i : ℕ} (hr : 5≤r) {t : ℚ}
    (ht₀ : c1RowBottom i≤t) (ht₁ : t≤c1RowTop i)
    (hd₀ : 0≤c1RowDeltaMin (min r 160) i) (hd : c1RowDeltaMin (min r 160) i≤ c1Delta r t) :
    let m := (t+(1-c1SupportRatio (r : ℚ))*c1Delta r t)/2
    c1RowMLow (min r 160) i≤m ∧ m≤c1RowMHigh (min r 160) i := by
  obtain ⟨_,Rlo,Rhi,Rhalf⟩ := c1RowR_bracket hr
  have Rlo' : 0≤1-c1RowRHigh (min r 160) := by linarith
  have Rhi' : 0≤1-c1SupportRatio (r : ℚ) := by linarith
  have L := mul_le_mul (sub_le_sub_left Rhi (1 : ℚ)) hd hd₀ Rhi'
  have U₀ := c1RowDelta_max (r:=r) ht₀
  have U := mul_le_mul (sub_le_sub_left Rlo (1 : ℚ)) U₀ (hd₀.trans hd)
    (show 0≤1-c1RowRLow (min r 160) by linarith)
  unfold c1RowMLow c1RowMHigh
  exact ⟨by linarith only [L,ht₀],by linarith only [U,ht₁]⟩

theorem c1RowReplay_C15 {n i b : ℕ}
    (hn : c1ScalarRowReplay n=true) (hi : 290 ≤ i) (hi' : i≤387)
    (ht : c1RowBottom i≤c1RowTMax n)
    (hd : c1RowDeltaMin n i/(1-c1RowDeltaMin n i)-1/(4*((n : ℚ)-1))≤c1RowTop i)
    (hSupport : c1RowDeltaMin n i*(1+c1ReplayRoot n 1 2)≤c1ReplayRoot n 1 2)
    (hb : b<16) :
    c1ClipStart (c1RowClasses n i) b (c1RowDeltaMin n i) (c1RowBottom i)
      (c1RowRHigh n) (c1RowMLow n i) (c1RowMHigh n i)=true := by
  have E := c1RowReplay_interval hn hi hi'
  unfold c1IntervalTest at E
  dsimp only at E
  have noSkip : ¬(c1RowTMax n<(i : ℚ)/1000 ∨
       (i : ℚ)/1000+1/1000<
          c1RowDeltaMin n i/(1-c1RowDeltaMin n i)-1/(4*((n : ℚ)-1))) :=
    not_or.mpr ⟨not_lt_of_ge ht,not_lt_of_ge hd⟩
  change (if c1RowTMax n<(i : ℚ)/1000 ∨
       (i : ℚ)/1000+1/1000<
          c1RowDeltaMin n i/(1-c1RowDeltaMin n i)-1/(4*((n : ℚ)-1)) then true else _) = true at E
  rw [if_neg noSkip] at E
  have B := (Bool.and_eq_true_iff.mp E).2
  have Elem (a i : ℕ) (hi : i<max 40 (2*n)) :
      ((List.range (max 40 (2*n))).map (c1ReplayRoot n a)).toArray[i]! =c1ReplayRoot n a i := by
    rw [getElem!_pos]
    · rw [List.getElem_toArray,List.getElem_map,List.getElem_range]
    · simpa using hi
  have E₀ : 2<max 40 (2*n) := (show 2<40 by decide).trans_le (le_max_left _ _)
  rw [Elem 1 2 E₀] at B
  change (if c1ReplayRoot n 1 2 < c1RowDeltaMin n i*(1+c1ReplayRoot n 1 2) then true else _)=true at B
  rw [if_neg (not_lt_of_ge hSupport)] at B
  have F := List.all_eq_true.mp (Bool.and_eq_true_iff.mp B).2 b (List.mem_range.mpr hb)
  have E₁ : 0<max 40 (2*n) := (show 0<40 by decide).trans_le (le_max_left _ _)
  rw [Elem 1 0 E₁,Elem 2 2 E₀] at F
  simp only [beq_iff_eq] at F
  let H := ((List.range (max 40 (2*n))).map (c1ReplayRoot n 1)).toArray
  let Es := ((List.range (max 40 (2*n))).map (c1ReplayRoot n 2)).toArray
  let m := c1RowMult n i
  have L : (List.range 15).map (fun b =>
      let hB := if b=14 then c1RowBasicH n else H[m*b]!
      let eB := if b=14 then c1RowBasicE n else Es[m*b]!
      (⟨hB,eB,max 1 (eB/c1RowRLow n)⟩ : C1ReplayCase)) =
      (List.range 15).map (c1RowCase n i) := by
    apply List.map_congr_left
    intro b hb
    have B := List.mem_range.mp hb
    have M : m*b<max 40 (2*n) := by
      have K := Nat.mul_le_mul_right b (c1RowMult_le n i)
      change m*b≤2*b at K
      have L := le_max_left 40 (2*n)
      omega
    dsimp only
    rw [show H[m*b]! =c1ReplayRoot n 1 (m*b) from Elem 1 _ M,
      show Es[m*b]! =c1ReplayRoot n 2 (m*b) from Elem 2 _ M]
    rfl
  change c1ClipStart
      (((List.range 15).map (fun b =>
        let hB := if b=14 then c1RowBasicH n else H[m*b]!
        let eB := if b=14 then c1RowBasicE n else Es[m*b]!
        (⟨hB,eB,max 1 (eB/c1RowRLow n)⟩ : C1ReplayCase))).toArray.push (c1RowSupportCase n))
      b (c1RowDeltaMin n i) (c1RowBottom i) (c1RowRHigh n)
      (c1RowMLow n i) (c1RowMHigh n i)=true at F
  rw [L] at F
  exact F

end HTTrees.Exterior
