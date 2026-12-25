module

public import HTTrees.TreeSupportMatchingRatios

@[expose] public section

namespace HTTrees.Exterior

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Lower rational sum for the binomial branch comparison in M1. -/
def matchingTerminalLower (k : ℕ) (l : ℚ) : ℚ :=
  ((List.range k).foldl (fun (p : ℚ × ℚ) i =>
    let y := p.1*((k:ℚ)-i)/((i:ℚ)+1)*(l-(i:ℚ)*(1-l)^2/(62-(i:ℚ)))
    (y,p.2+y)) (1,0)).2

def matchingTerminalCell (k m : ℕ) (c : ℚ) : Bool :=
  let l := (m:ℚ)/1000
  let b := ((m:ℚ)+1)/1000
  decide (b^2<c*(1+(1-b)*matchingTerminalLower k l))

private def cell5 (m : ℕ) : Bool := matchingTerminalCell 5 m (6/100)

private theorem block5_0 : (List.range' 200 30).all cell5=true := by decide +kernel
private theorem block5_1 : (List.range' 230 30).all cell5=true := by decide +kernel
private theorem block5_2 : (List.range' 260 30).all cell5=true := by decide +kernel
private theorem block5_3 : (List.range' 290 30).all cell5=true := by decide +kernel
private theorem block5_4 : (List.range' 320 30).all cell5=true := by decide +kernel
private theorem block5_5 : (List.range' 350 30).all cell5=true := by decide +kernel
private theorem block5_6 : (List.range' 380 30).all cell5=true := by decide +kernel
private theorem block5_7 : (List.range' 410 30).all cell5=true := by decide +kernel
private theorem block5_8 : (List.range' 440 30).all cell5=true := by decide +kernel
private theorem block5_9 : (List.range' 470 30).all cell5=true := by decide +kernel

theorem matching_terminal_cells_5 (m : ℕ) (hm : 200≤m) (hm' : m<500) :
    matchingTerminalCell 5 m (6/100)=true := by
  change cell5 m=true
  by_cases H0 : m<230
  · exact (List.all_eq_true.mp block5_0) m (List.mem_range'_1.mpr (by omega))
  by_cases H1 : m<260
  · exact (List.all_eq_true.mp block5_1) m (List.mem_range'_1.mpr (by omega))
  by_cases H2 : m<290
  · exact (List.all_eq_true.mp block5_2) m (List.mem_range'_1.mpr (by omega))
  by_cases H3 : m<320
  · exact (List.all_eq_true.mp block5_3) m (List.mem_range'_1.mpr (by omega))
  by_cases H4 : m<350
  · exact (List.all_eq_true.mp block5_4) m (List.mem_range'_1.mpr (by omega))
  by_cases H5 : m<380
  · exact (List.all_eq_true.mp block5_5) m (List.mem_range'_1.mpr (by omega))
  by_cases H6 : m<410
  · exact (List.all_eq_true.mp block5_6) m (List.mem_range'_1.mpr (by omega))
  by_cases H7 : m<440
  · exact (List.all_eq_true.mp block5_7) m (List.mem_range'_1.mpr (by omega))
  by_cases H8 : m<470
  · exact (List.all_eq_true.mp block5_8) m (List.mem_range'_1.mpr (by omega))
  exact (List.all_eq_true.mp block5_9) m (List.mem_range'_1.mpr (by omega))

private def cell6 (m : ℕ) : Bool := matchingTerminalCell 6 m (415/10000)

private theorem block6_0 : (List.range' 200 30).all cell6=true := by decide +kernel
private theorem block6_1 : (List.range' 230 30).all cell6=true := by decide +kernel
private theorem block6_2 : (List.range' 260 30).all cell6=true := by decide +kernel
private theorem block6_3 : (List.range' 290 30).all cell6=true := by decide +kernel
private theorem block6_4 : (List.range' 320 30).all cell6=true := by decide +kernel
private theorem block6_5 : (List.range' 350 30).all cell6=true := by decide +kernel
private theorem block6_6 : (List.range' 380 30).all cell6=true := by decide +kernel
private theorem block6_7 : (List.range' 410 30).all cell6=true := by decide +kernel
private theorem block6_8 : (List.range' 440 30).all cell6=true := by decide +kernel
private theorem block6_9 : (List.range' 470 30).all cell6=true := by decide +kernel

theorem matching_terminal_cells_6 (m : ℕ) (hm : 200≤m) (hm' : m<500) :
    matchingTerminalCell 6 m (415/10000)=true := by
  change cell6 m=true
  by_cases H0 : m<230
  · exact (List.all_eq_true.mp block6_0) m (List.mem_range'_1.mpr (by omega))
  by_cases H1 : m<260
  · exact (List.all_eq_true.mp block6_1) m (List.mem_range'_1.mpr (by omega))
  by_cases H2 : m<290
  · exact (List.all_eq_true.mp block6_2) m (List.mem_range'_1.mpr (by omega))
  by_cases H3 : m<320
  · exact (List.all_eq_true.mp block6_3) m (List.mem_range'_1.mpr (by omega))
  by_cases H4 : m<350
  · exact (List.all_eq_true.mp block6_4) m (List.mem_range'_1.mpr (by omega))
  by_cases H5 : m<380
  · exact (List.all_eq_true.mp block6_5) m (List.mem_range'_1.mpr (by omega))
  by_cases H6 : m<410
  · exact (List.all_eq_true.mp block6_6) m (List.mem_range'_1.mpr (by omega))
  by_cases H7 : m<440
  · exact (List.all_eq_true.mp block6_7) m (List.mem_range'_1.mpr (by omega))
  by_cases H8 : m<470
  · exact (List.all_eq_true.mp block6_8) m (List.mem_range'_1.mpr (by omega))
  exact (List.all_eq_true.mp block6_9) m (List.mem_range'_1.mpr (by omega))

#print axioms matching_terminal_cells_5
#print axioms matching_terminal_cells_6

end HTTrees.Exterior
