module

public import HTTrees.C1GridExtraction
public import HTTrees.C1Bisection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

def c1RowRLow (n : ℕ) : ℚ := c1SupportRatio n
def c1RowRHigh (n : ℕ) : ℚ := if n=160 then c1Rho else c1SupportRatio n

def c1RowWTerm (n j i : ℕ) : ℚ :=
  (n : ℚ)*(c1ReplayRoot n 2 i/c1RowRLow n-1)*c1ReplayRoot n 1 i*
    (1-c1Hit (min 14 ((i+1)/2))*c1RowDeltaMin n j)/((i : ℚ)-2)

def c1RowW (n j : ℕ) : ℚ :=
  if n=160 then 475/10000
  else (List.range (2*n-3)).foldl (fun w i => max w (c1RowWTerm n j (i+3))) 0

private theorem foldl_max_init (a : ℚ) (L : List ℕ) (f : ℕ → ℚ) :
    a≤ L.foldl (fun x i => max x (f i)) a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons i L ih => exact (le_max_left a (f i)).trans (ih _)

private theorem foldl_max_mem (a : ℚ) (L : List ℕ) (f : ℕ → ℚ) {i : ℕ} (hi : i∈L) :
    f i≤ L.foldl (fun x j => max x (f j)) a := by
  induction L generalizing a with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (le_max_right a (f i)).trans (foldl_max_init _ _ _)
    · exact ih _ hi

theorem c1RowW_nonneg (n j : ℕ) : 0≤ c1RowW n j := by
  unfold c1RowW
  split
  · norm_num
  · exact foldl_max_init 0 _ _

theorem c1RowW_term_le {n j i : ℕ} (hn : n≠160) (hi : 3≤ i) (hi' : i<2*n) :
    c1RowWTerm n j i≤ c1RowW n j := by
  rw [c1RowW,if_neg hn]
  have E := foldl_max_mem 0 (List.range (2*n-3)) (fun k => c1RowWTerm n j (k+3))
    (i:=i-3) (List.mem_range.mpr (by omega))
  rwa [show i-3+3=i by omega] at E

private theorem foldl_congr_mem (L : List ℕ) (f g : ℚ → ℕ → ℚ) (a : ℚ)
    (h : ∀ a i,i∈L → f a i=g a i) : L.foldl f a=L.foldl g a := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons,List.foldl_cons,h a i List.mem_cons_self]
    exact ih _ (fun b j hj => h b j (List.mem_cons_of_mem _ hj))

theorem c1RowReplay_C13 {n j : ℕ}
    (hn : c1ScalarRowReplay n=true) (hj : 290≤ j) (hj' : j≤387)
    (ht : c1RowBottom j≤ c1RowTMax n)
    (hd : c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))≤ c1RowTop j)
    (hSupport : c1RowDeltaMin n j*(1+c1ReplayRoot n 1 2)≤ c1ReplayRoot n 1 2) :
    c1RowW n j/(c1RowBottom j+(1/2-c1RowRHigh n)*c1RowDeltaMin n j) <
      1-c1RowTop j+(88/100)*(1/2-c1RowTop j)/(1-c1Rho)-(106/100)*(1-c1RowRLow n) := by
  have E := c1RowReplay_interval hn hj hj'
  unfold c1IntervalTest at E
  dsimp only at E
  have noSkip : ¬(c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))) :=
    not_or.mpr ⟨not_lt_of_ge ht,not_lt_of_ge hd⟩
  have F := E
  change (if c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1)) then true else _) = true at F
  rw [if_neg noSkip] at F
  have B := (Bool.and_eq_true_iff.mp F).2
  have Elem (a i : ℕ) (hi : i<max 40 (2*n)) :
      ((List.range (max 40 (2*n))).map (c1ReplayRoot n a)).toArray[i]! =c1ReplayRoot n a i := by
    rw [getElem!_pos]
    · rw [List.getElem_toArray,List.getElem_map,List.getElem_range]
    · simpa using hi
  have E₀ : 2<max 40 (2*n) := (show 2<40 by decide).trans_le (le_max_left _ _)
  rw [Elem 1 2 E₀] at B
  have G := not_lt_of_ge hSupport
  change (if c1ReplayRoot n 1 2 < c1RowDeltaMin n j*(1+c1ReplayRoot n 1 2) then true else _)=true at B
  rw [if_neg G] at B
  have C := of_decide_eq_true (Bool.and_eq_true_iff.mp B).1
  have W : (List.range (2*n-3)).foldl (fun acc j₀ => max acc
      ((n : ℚ)*(((List.range (max 40 (2*n))).map (c1ReplayRoot n 2)).toArray[j₀+3]!/c1SupportRatio n-1)*
        ((List.range (max 40 (2*n))).map (c1ReplayRoot n 1)).toArray[j₀+3]!*
        (1-c1Hit (min 14 ((j₀+3+1)/2))*c1RowDeltaMin n j)/((↑(j₀+3) : ℚ)-2))) 0 =
      (List.range (2*n-3)).foldl (fun acc j₀ => max acc (c1RowWTerm n j (j₀+3))) 0 := by
    apply foldl_congr_mem
    intro w i hi
    have H := List.mem_range.mp hi
    have hi' : i+3<max 40 (2*n) := by have := le_max_right 40 (2*n); omega
    rw [Elem 2 _ hi',Elem 1 _ hi']
    rfl
  by_cases h : n=160
  · simpa [c1RowW,c1RowDeltaMin,c1RowBottom,c1RowTop,c1RowRLow,c1RowRHigh,h] using C
  · simpa [c1RowW,c1RowDeltaMin,c1RowBottom,c1RowTop,c1RowRLow,c1RowRHigh,h,← W] using C

#print axioms c1RowReplay_C13
#print axioms c1RowW_term_le

end HTTrees.Exterior
