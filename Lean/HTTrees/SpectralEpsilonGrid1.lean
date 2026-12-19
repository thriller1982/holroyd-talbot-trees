module

public import HTTrees.SpectralEpsilonFast
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem eps1deg2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 2 := by
  by_cases h0 : u ≤ (1081/2500)
  · exact ⟨(0/1),(1081/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1007/2000)
  · exact ⟨(1081/2500),(1007/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (5597/10000)
  · exact ⟨(1007/2000),(5597/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (631/1000)
  · exact ⟨(5597/10000),(631/1000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (973/1250)
  · exact ⟨(631/1000),(973/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(973/1250),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 3 := by
  by_cases h0 : u ≤ (121/250)
  · exact ⟨(0/1),(121/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1337/2500)
  · exact ⟨(121/250),(1337/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (5589/10000)
  · exact ⟨(1337/2500),(5589/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (717/1250)
  · exact ⟨(5589/10000),(717/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (5839/10000)
  · exact ⟨(717/1250),(5839/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2959/5000)
  · exact ⟨(5839/10000),(2959/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2991/5000)
  · exact ⟨(2959/5000),(2991/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (6037/10000)
  · exact ⟨(2991/5000),(6037/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3043/5000)
  · exact ⟨(6037/10000),(3043/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (6131/10000)
  · exact ⟨(3043/5000),(6131/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (247/400)
  · exact ⟨(6131/10000),(247/400),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (3109/5000)
  · exact ⟨(247/400),(3109/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (3131/5000)
  · exact ⟨(3109/5000),(3131/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (1577/2500)
  · exact ⟨(3131/5000),(1577/2500),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (3179/5000)
  · exact ⟨(1577/2500),(3179/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (3207/5000)
  · exact ⟨(3179/5000),(3207/5000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (6479/10000)
  · exact ⟨(3207/5000),(6479/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6559/10000)
  · exact ⟨(6479/10000),(6559/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (6661/10000)
  · exact ⟨(6559/10000),(6661/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (3401/5000)
  · exact ⟨(6661/10000),(3401/5000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (3507/5000)
  · exact ⟨(3401/5000),(3507/5000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (3689/5000)
  · exact ⟨(3507/5000),(3689/5000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (8159/10000)
  · exact ⟨(3689/5000),(8159/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8159/10000),(19/20),by norm_num,le_of_not_ge h22,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 4 := by
  by_cases h0 : u ≤ (5423/10000)
  · exact ⟨(0/1),(5423/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (372/625)
  · exact ⟨(5423/10000),(372/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1549/2500)
  · exact ⟨(372/625),(1549/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (6341/10000)
  · exact ⟨(1549/2500),(6341/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (3219/5000)
  · exact ⟨(6341/10000),(3219/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (6509/10000)
  · exact ⟨(3219/5000),(6509/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (6563/10000)
  · exact ⟨(6509/10000),(6563/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (6607/10000)
  · exact ⟨(6563/10000),(6607/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (6643/10000)
  · exact ⟨(6607/10000),(6643/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (6673/10000)
  · exact ⟨(6643/10000),(6673/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (67/100)
  · exact ⟨(6673/10000),(67/100),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (6723/10000)
  · exact ⟨(67/100),(6723/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (843/1250)
  · exact ⟨(6723/10000),(843/1250),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6763/10000)
  · exact ⟨(843/1250),(6763/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (6781/10000)
  · exact ⟨(6763/10000),(6781/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (3399/5000)
  · exact ⟨(6781/10000),(3399/5000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (3407/5000)
  · exact ⟨(3399/5000),(3407/5000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6829/10000)
  · exact ⟨(3407/5000),(6829/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (1711/2500)
  · exact ⟨(6829/10000),(1711/2500),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (3429/5000)
  · exact ⟨(1711/2500),(3429/5000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (859/1250)
  · exact ⟨(3429/5000),(859/1250),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (3443/5000)
  · exact ⟨(859/1250),(3443/5000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (69/100)
  · exact ⟨(3443/5000),(69/100),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (1383/2000)
  · exact ⟨(69/100),(1383/2000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (693/1000)
  · exact ⟨(1383/2000),(693/1000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (3473/5000)
  · exact ⟨(693/1000),(3473/5000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (3481/5000)
  · exact ⟨(3473/5000),(3481/5000),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (6979/10000)
  · exact ⟨(3481/5000),(6979/10000),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (3499/5000)
  · exact ⟨(6979/10000),(3499/5000),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (3509/5000)
  · exact ⟨(3499/5000),(3509/5000),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (88/125)
  · exact ⟨(3509/5000),(88/125),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h31 : u ≤ (1413/2000)
  · exact ⟨(88/125),(1413/2000),by norm_num,le_of_not_ge h30,h31,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h32 : u ≤ (7093/10000)
  · exact ⟨(1413/2000),(7093/10000),by norm_num,le_of_not_ge h31,h32,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h33 : u ≤ (3563/5000)
  · exact ⟨(7093/10000),(3563/5000),by norm_num,le_of_not_ge h32,h33,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h34 : u ≤ (1433/2000)
  · exact ⟨(3563/5000),(1433/2000),by norm_num,le_of_not_ge h33,h34,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h35 : u ≤ (1803/2500)
  · exact ⟨(1433/2000),(1803/2500),by norm_num,le_of_not_ge h34,h35,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h36 : u ≤ (7271/10000)
  · exact ⟨(1803/2500),(7271/10000),by norm_num,le_of_not_ge h35,h36,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h37 : u ≤ (7347/10000)
  · exact ⟨(7271/10000),(7347/10000),by norm_num,le_of_not_ge h36,h37,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h38 : u ≤ (7451/10000)
  · exact ⟨(7347/10000),(7451/10000),by norm_num,le_of_not_ge h37,h38,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h39 : u ≤ (7603/10000)
  · exact ⟨(7451/10000),(7603/10000),by norm_num,le_of_not_ge h38,h39,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h40 : u ≤ (7847/10000)
  · exact ⟨(7603/10000),(7847/10000),by norm_num,le_of_not_ge h39,h40,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h41 : u ≤ (8307/10000)
  · exact ⟨(7847/10000),(8307/10000),by norm_num,le_of_not_ge h40,h41,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h42 : u ≤ (237/250)
  · exact ⟨(8307/10000),(237/250),by norm_num,le_of_not_ge h41,h42,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h42,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg5 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 5 := by
  by_cases h0 : u ≤ (2949/5000)
  · exact ⟨(0/1),(2949/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (404/625)
  · exact ⟨(2949/5000),(404/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (6731/10000)
  · exact ⟨(404/625),(6731/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3447/5000)
  · exact ⟨(6731/10000),(3447/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (438/625)
  · exact ⟨(3447/5000),(438/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3547/5000)
  · exact ⟨(438/625),(3547/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1791/2500)
  · exact ⟨(3547/5000),(1791/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (903/1250)
  · exact ⟨(1791/2500),(903/1250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (7277/10000)
  · exact ⟨(903/1250),(7277/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (3663/5000)
  · exact ⟨(7277/10000),(3663/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (7373/10000)
  · exact ⟨(3663/5000),(7373/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (7419/10000)
  · exact ⟨(7373/10000),(7419/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (3733/5000)
  · exact ⟨(7419/10000),(3733/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (1879/2500)
  · exact ⟨(3733/5000),(1879/2500),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (757/1000)
  · exact ⟨(1879/2500),(757/1000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (7631/10000)
  · exact ⟨(757/1000),(7631/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (7703/10000)
  · exact ⟨(7631/10000),(7703/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (487/625)
  · exact ⟨(7703/10000),(487/625),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (7909/10000)
  · exact ⟨(487/625),(7909/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (323/400)
  · exact ⟨(7909/10000),(323/400),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (8339/10000)
  · exact ⟨(323/400),(8339/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (8847/10000)
  · exact ⟨(8339/10000),(8847/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8847/10000),(19/20),by norm_num,le_of_not_ge h21,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 6 := by
  by_cases h0 : u ≤ (6279/10000)
  · exact ⟨(0/1),(6279/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1719/2500)
  · exact ⟨(6279/10000),(1719/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7163/10000)
  · exact ⟨(1719/2500),(7163/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3671/5000)
  · exact ⟨(7163/10000),(3671/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7471/10000)
  · exact ⟨(3671/5000),(7471/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3787/5000)
  · exact ⟨(7471/10000),(3787/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (3831/5000)
  · exact ⟨(3787/5000),(3831/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (3871/5000)
  · exact ⟨(3831/5000),(3871/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (391/500)
  · exact ⟨(3871/5000),(391/500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7899/10000)
  · exact ⟨(391/500),(7899/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1597/2000)
  · exact ⟨(7899/10000),(1597/2000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (2021/2500)
  · exact ⟨(1597/2000),(2021/2500),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (4103/5000)
  · exact ⟨(2021/2500),(4103/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (8371/10000)
  · exact ⟨(4103/5000),(8371/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (539/625)
  · exact ⟨(8371/10000),(539/625),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (4549/5000)
  · exact ⟨(539/625),(4549/5000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4549/5000),(19/20),by norm_num,le_of_not_ge h15,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg7 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 7 := by
  by_cases h0 : u ≤ (6591/10000)
  · exact ⟨(0/1),(6591/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7211/10000)
  · exact ⟨(6591/10000),(7211/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7511/10000)
  · exact ⟨(7211/10000),(7511/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (77/100)
  · exact ⟨(7511/10000),(77/100),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (98/125)
  · exact ⟨(77/100),(98/125),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3977/5000)
  · exact ⟨(98/125),(3977/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1007/1250)
  · exact ⟨(3977/5000),(1007/1250),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1631/2000)
  · exact ⟨(1007/1250),(1631/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4129/5000)
  · exact ⟨(1631/2000),(4129/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (67/80)
  · exact ⟨(4129/5000),(67/80),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (213/250)
  · exact ⟨(67/80),(213/250),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (4361/5000)
  · exact ⟨(213/250),(4361/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (4529/5000)
  · exact ⟨(4361/5000),(4529/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4529/5000),(19/20),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg8 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 8 := by
  by_cases h0 : u ≤ (428/625)
  · exact ⟨(0/1),(428/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7481/10000)
  · exact ⟨(428/625),(7481/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (3893/5000)
  · exact ⟨(7481/10000),(3893/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (399/500)
  · exact ⟨(3893/5000),(399/500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2031/2500)
  · exact ⟨(399/500),(2031/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1649/2000)
  · exact ⟨(2031/2500),(1649/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2089/2500)
  · exact ⟨(1649/2000),(2089/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2117/2500)
  · exact ⟨(2089/2500),(2117/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8593/10000)
  · exact ⟨(2117/2500),(8593/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2187/2500)
  · exact ⟨(8593/10000),(2187/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (8969/10000)
  · exact ⟨(2187/2500),(8969/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (4681/5000)
  · exact ⟨(8969/10000),(4681/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4681/5000),(19/20),by norm_num,le_of_not_ge h11,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg9 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 9 := by
  by_cases h0 : u ≤ (883/1250)
  · exact ⟨(0/1),(883/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (963/1250)
  · exact ⟨(883/1250),(963/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (801/1000)
  · exact ⟨(963/1250),(801/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2051/2500)
  · exact ⟨(801/1000),(2051/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8349/10000)
  · exact ⟨(2051/2500),(8349/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8471/10000)
  · exact ⟨(8349/10000),(8471/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8587/10000)
  · exact ⟨(8471/10000),(8587/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2177/2500)
  · exact ⟨(8587/10000),(2177/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (177/200)
  · exact ⟨(2177/2500),(177/200),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4521/5000)
  · exact ⟨(177/200),(4521/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (9361/10000)
  · exact ⟨(4521/5000),(9361/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9361/10000),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg10 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 10 := by
  by_cases h0 : u ≤ (7249/10000)
  · exact ⟨(0/1),(7249/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7891/10000)
  · exact ⟨(7249/10000),(7891/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4097/5000)
  · exact ⟨(7891/10000),(4097/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1677/2000)
  · exact ⟨(4097/5000),(1677/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8527/10000)
  · exact ⟨(1677/2000),(8527/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8649/10000)
  · exact ⟨(8527/10000),(8649/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1753/2000)
  · exact ⟨(8649/10000),(1753/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (889/1000)
  · exact ⟨(1753/2000),(889/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (2261/2500)
  · exact ⟨(889/1000),(2261/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2317/2500)
  · exact ⟨(2261/2500),(2317/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2317/2500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg11 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 11 := by
  by_cases h0 : u ≤ (463/625)
  · exact ⟨(0/1),(463/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8049/10000)
  · exact ⟨(463/625),(8049/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8347/10000)
  · exact ⟨(8049/10000),(8347/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8533/10000)
  · exact ⟨(8347/10000),(8533/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (542/625)
  · exact ⟨(8533/10000),(542/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8791/10000)
  · exact ⟨(542/625),(8791/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4453/5000)
  · exact ⟨(8791/10000),(4453/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9033/10000)
  · exact ⟨(4453/5000),(9033/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4597/5000)
  · exact ⟨(9033/10000),(4597/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4723/5000)
  · exact ⟨(4597/5000),(4723/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4723/5000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg12 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 12 := by
  by_cases h0 : u ≤ (7547/10000)
  · exact ⟨(0/1),(7547/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1637/2000)
  · exact ⟨(7547/10000),(1637/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8477/10000)
  · exact ⟨(1637/2000),(8477/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8657/10000)
  · exact ⟨(8477/10000),(8657/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8791/10000)
  · exact ⟨(8657/10000),(8791/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4453/5000)
  · exact ⟨(8791/10000),(4453/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4509/5000)
  · exact ⟨(4453/5000),(4509/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9143/10000)
  · exact ⟨(4509/5000),(9143/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9307/10000)
  · exact ⟨(9143/10000),(9307/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9307/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg13 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 13 := by
  by_cases h0 : u ≤ (767/1000)
  · exact ⟨(0/1),(767/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4151/5000)
  · exact ⟨(767/1000),(4151/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8587/10000)
  · exact ⟨(4151/5000),(8587/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8761/10000)
  · exact ⟨(8587/10000),(8761/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (889/1000)
  · exact ⟨(8761/10000),(889/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9/10)
  · exact ⟨(889/1000),(9/10),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2277/2500)
  · exact ⟨(9/10),(2277/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (923/1000)
  · exact ⟨(2277/2500),(923/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4697/5000)
  · exact ⟨(923/1000),(4697/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4697/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg14 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 14 := by
  by_cases h0 : u ≤ (389/500)
  · exact ⟨(0/1),(389/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1681/2000)
  · exact ⟨(389/500),(1681/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4341/5000)
  · exact ⟨(1681/2000),(4341/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (177/200)
  · exact ⟨(4341/5000),(177/200),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8973/10000)
  · exact ⟨(177/200),(8973/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9079/10000)
  · exact ⟨(8973/10000),(9079/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9183/10000)
  · exact ⟨(9079/10000),(9183/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9301/10000)
  · exact ⟨(9183/10000),(9301/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4731/5000)
  · exact ⟨(9301/10000),(4731/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg15 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 15 := by
  by_cases h0 : u ≤ (3939/5000)
  · exact ⟨(0/1),(3939/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1699/2000)
  · exact ⟨(3939/5000),(1699/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2191/2500)
  · exact ⟨(1699/2000),(2191/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (357/400)
  · exact ⟨(2191/2500),(357/400),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9043/10000)
  · exact ⟨(357/400),(9043/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1143/1250)
  · exact ⟨(9043/10000),(1143/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9243/10000)
  · exact ⟨(1143/1250),(9243/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2339/2500)
  · exact ⟨(9243/10000),(2339/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2339/2500),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg16 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 16 := by
  by_cases h0 : u ≤ (7967/10000)
  · exact ⟨(0/1),(7967/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (536/625)
  · exact ⟨(7967/10000),(536/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8837/10000)
  · exact ⟨(536/625),(8837/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (562/625)
  · exact ⟨(8837/10000),(562/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1821/2000)
  · exact ⟨(562/625),(1821/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9201/10000)
  · exact ⟨(1821/2000),(9201/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1859/2000)
  · exact ⟨(9201/10000),(1859/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9403/10000)
  · exact ⟨(1859/2000),(9403/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9403/10000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg17 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 17 := by
  by_cases h0 : u ≤ (503/625)
  · exact ⟨(0/1),(503/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8647/10000)
  · exact ⟨(503/625),(8647/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8901/10000)
  · exact ⟨(8647/10000),(8901/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (181/200)
  · exact ⟨(8901/10000),(181/200),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4579/5000)
  · exact ⟨(181/200),(4579/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9249/10000)
  · exact ⟨(4579/5000),(9249/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9339/10000)
  · exact ⟨(9249/10000),(9339/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9441/10000)
  · exact ⟨(9339/10000),(9441/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9441/10000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg18 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 18 := by
  by_cases h0 : u ≤ (8121/10000)
  · exact ⟨(0/1),(8121/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1089/1250)
  · exact ⟨(8121/10000),(1089/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4479/5000)
  · exact ⟨(1089/1250),(4479/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4551/5000)
  · exact ⟨(4479/5000),(4551/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1841/2000)
  · exact ⟨(4551/5000),(1841/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2323/2500)
  · exact ⟨(1841/2000),(2323/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9377/10000)
  · exact ⟨(2323/2500),(9377/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4737/5000)
  · exact ⟨(9377/10000),(4737/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4737/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg19 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 19 := by
  by_cases h0 : u ≤ (8189/10000)
  · exact ⟨(0/1),(8189/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (877/1000)
  · exact ⟨(8189/10000),(877/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9009/10000)
  · exact ⟨(877/1000),(9009/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9147/10000)
  · exact ⟨(9009/10000),(9147/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4623/5000)
  · exact ⟨(9147/10000),(4623/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9329/10000)
  · exact ⟨(4623/5000),(9329/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9409/10000)
  · exact ⟨(9329/10000),(9409/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9409/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg20 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 20 := by
  by_cases h0 : u ≤ (8251/10000)
  · exact ⟨(0/1),(8251/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8823/10000)
  · exact ⟨(8251/10000),(8823/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1811/2000)
  · exact ⟨(8823/10000),(1811/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2297/2500)
  · exact ⟨(1811/2000),(2297/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4641/5000)
  · exact ⟨(2297/2500),(4641/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9361/10000)
  · exact ⟨(4641/5000),(9361/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9437/10000)
  · exact ⟨(9361/10000),(9437/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9437/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg21 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 21 := by
  by_cases h0 : u ≤ (2077/2500)
  · exact ⟨(0/1),(2077/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8871/10000)
  · exact ⟨(2077/2500),(8871/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9097/10000)
  · exact ⟨(8871/10000),(9097/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (369/400)
  · exact ⟨(9097/10000),(369/400),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1863/2000)
  · exact ⟨(369/400),(1863/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (939/1000)
  · exact ⟨(1863/2000),(939/1000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4731/5000)
  · exact ⟨(939/1000),(4731/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg22 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 22 := by
  by_cases h0 : u ≤ (4181/5000)
  · exact ⟨(0/1),(4181/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2229/2500)
  · exact ⟨(4181/5000),(2229/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1827/2000)
  · exact ⟨(2229/2500),(1827/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4629/5000)
  · exact ⟨(1827/2000),(4629/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (584/625)
  · exact ⟨(4629/5000),(584/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1883/2000)
  · exact ⟨(584/625),(1883/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9483/10000)
  · exact ⟨(1883/2000),(9483/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9483/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg23 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 23 := by
  by_cases h0 : u ≤ (8411/10000)
  · exact ⟨(0/1),(8411/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2239/2500)
  · exact ⟨(8411/10000),(2239/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9169/10000)
  · exact ⟨(2239/2500),(9169/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1161/1250)
  · exact ⟨(9169/10000),(1161/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9371/10000)
  · exact ⟨(1161/1250),(9371/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9439/10000)
  · exact ⟨(9371/10000),(9439/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9439/10000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg24 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 24 := by
  by_cases h0 : u ≤ (8457/10000)
  · exact ⟨(0/1),(8457/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4497/5000)
  · exact ⟨(8457/10000),(4497/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9201/10000)
  · exact ⟨(4497/5000),(9201/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2329/2500)
  · exact ⟨(9201/10000),(2329/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1879/2000)
  · exact ⟨(2329/2500),(1879/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (473/500)
  · exact ⟨(1879/2000),(473/500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(473/500),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg25 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 25 := by
  by_cases h0 : u ≤ (8501/10000)
  · exact ⟨(0/1),(8501/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9029/10000)
  · exact ⟨(8501/10000),(9029/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (923/1000)
  · exact ⟨(9029/10000),(923/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9341/10000)
  · exact ⟨(923/1000),(9341/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9417/10000)
  · exact ⟨(9341/10000),(9417/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4739/5000)
  · exact ⟨(9417/10000),(4739/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4739/5000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg26 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 26 := by
  by_cases h0 : u ≤ (8541/10000)
  · exact ⟨(0/1),(8541/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9061/10000)
  · exact ⟨(8541/10000),(9061/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9257/10000)
  · exact ⟨(9061/10000),(9257/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2341/2500)
  · exact ⟨(9257/10000),(2341/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9437/10000)
  · exact ⟨(2341/2500),(9437/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1187/1250)
  · exact ⟨(9437/10000),(1187/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1187/1250),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg27 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 27 := by
  by_cases h0 : u ≤ (8579/10000)
  · exact ⟨(0/1),(8579/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9091/10000)
  · exact ⟨(8579/10000),(9091/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4641/5000)
  · exact ⟨(9091/10000),(4641/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4693/5000)
  · exact ⟨(4641/5000),(4693/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (591/625)
  · exact ⟨(4693/5000),(591/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(591/625),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg28 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 28 := by
  by_cases h0 : u ≤ (1723/2000)
  · exact ⟨(0/1),(1723/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9119/10000)
  · exact ⟨(1723/2000),(9119/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1861/2000)
  · exact ⟨(9119/10000),(1861/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1881/2000)
  · exact ⟨(1861/2000),(1881/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9473/10000)
  · exact ⟨(1881/2000),(9473/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9473/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg29 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 29 := by
  by_cases h0 : u ≤ (8649/10000)
  · exact ⟨(0/1),(8649/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1829/2000)
  · exact ⟨(8649/10000),(1829/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9327/10000)
  · exact ⟨(1829/2000),(9327/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (589/625)
  · exact ⟨(9327/10000),(589/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9489/10000)
  · exact ⟨(589/625),(9489/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9489/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg30 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 30 := by
  by_cases h0 : u ≤ (8681/10000)
  · exact ⟨(0/1),(8681/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (917/1000)
  · exact ⟨(8681/10000),(917/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9347/10000)
  · exact ⟨(917/1000),(9347/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9441/10000)
  · exact ⟨(9347/10000),(9441/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9441/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg31 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 31 := by
  by_cases h0 : u ≤ (8711/10000)
  · exact ⟨(0/1),(8711/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9193/10000)
  · exact ⟨(8711/10000),(9193/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4683/5000)
  · exact ⟨(9193/10000),(4683/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9457/10000)
  · exact ⟨(4683/5000),(9457/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9457/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg32 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 32 := by
  by_cases h0 : u ≤ (437/500)
  · exact ⟨(0/1),(437/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4607/5000)
  · exact ⟨(437/500),(4607/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9383/10000)
  · exact ⟨(4607/5000),(9383/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (592/625)
  · exact ⟨(9383/10000),(592/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(592/625),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg33 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 33 := by
  by_cases h0 : u ≤ (8767/10000)
  · exact ⟨(0/1),(8767/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1847/2000)
  · exact ⟨(8767/10000),(1847/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (47/50)
  · exact ⟨(1847/2000),(47/50),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4743/5000)
  · exact ⟨(47/50),(4743/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4743/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg34 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 34 := by
  by_cases h0 : u ≤ (8793/10000)
  · exact ⟨(0/1),(8793/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4627/5000)
  · exact ⟨(8793/10000),(4627/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1883/2000)
  · exact ⟨(4627/5000),(1883/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9499/10000)
  · exact ⟨(1883/2000),(9499/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9499/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg35 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 35 := by
  by_cases h0 : u ≤ (4409/5000)
  · exact ⟨(0/1),(4409/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9273/10000)
  · exact ⟨(4409/5000),(9273/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (943/1000)
  · exact ⟨(9273/10000),(943/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(943/1000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg36 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 36 := by
  by_cases h0 : u ≤ (4421/5000)
  · exact ⟨(0/1),(4421/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (929/1000)
  · exact ⟨(4421/5000),(929/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2361/2500)
  · exact ⟨(929/1000),(2361/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2361/2500),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg37 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 37 := by
  by_cases h0 : u ≤ (554/625)
  · exact ⟨(0/1),(554/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4653/5000)
  · exact ⟨(554/625),(4653/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9457/10000)
  · exact ⟨(4653/5000),(9457/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9457/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg38 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 38 := by
  by_cases h0 : u ≤ (4443/5000)
  · exact ⟨(0/1),(4443/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4661/5000)
  · exact ⟨(4443/5000),(4661/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (947/1000)
  · exact ⟨(4661/5000),(947/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg39 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 39 := by
  by_cases h0 : u ≤ (4453/5000)
  · exact ⟨(0/1),(4453/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9337/10000)
  · exact ⟨(4453/5000),(9337/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4741/5000)
  · exact ⟨(9337/10000),(4741/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4741/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg40 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 40 := by
  by_cases h0 : u ≤ (4463/5000)
  · exact ⟨(0/1),(4463/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9351/10000)
  · exact ⟨(4463/5000),(9351/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9493/10000)
  · exact ⟨(9351/10000),(9493/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9493/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg41 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 41 := by
  by_cases h0 : u ≤ (1789/2000)
  · exact ⟨(0/1),(1789/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2341/2500)
  · exact ⟨(1789/2000),(2341/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2341/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg42 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 42 := by
  by_cases h0 : u ≤ (8963/10000)
  · exact ⟨(0/1),(8963/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9377/10000)
  · exact ⟨(8963/10000),(9377/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9377/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg43 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 43 := by
  by_cases h0 : u ≤ (8981/10000)
  · exact ⟨(0/1),(8981/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (939/1000)
  · exact ⟨(8981/10000),(939/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(939/1000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg44 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 44 := by
  by_cases h0 : u ≤ (4499/5000)
  · exact ⟨(0/1),(4499/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9401/10000)
  · exact ⟨(4499/5000),(9401/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9401/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg45 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 45 := by
  by_cases h0 : u ≤ (4507/5000)
  · exact ⟨(0/1),(4507/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9413/10000)
  · exact ⟨(4507/5000),(9413/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9413/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg46 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 46 := by
  by_cases h0 : u ≤ (903/1000)
  · exact ⟨(0/1),(903/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (589/625)
  · exact ⟨(903/1000),(589/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(589/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg47 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 47 := by
  by_cases h0 : u ≤ (1809/2000)
  · exact ⟨(0/1),(1809/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4717/5000)
  · exact ⟨(1809/2000),(4717/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4717/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg48 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 48 := by
  by_cases h0 : u ≤ (9059/10000)
  · exact ⟨(0/1),(9059/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2361/2500)
  · exact ⟨(9059/10000),(2361/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2361/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg49 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 49 := by
  by_cases h0 : u ≤ (9073/10000)
  · exact ⟨(0/1),(9073/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9453/10000)
  · exact ⟨(9073/10000),(9453/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9453/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg50 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 50 := by
  by_cases h0 : u ≤ (9087/10000)
  · exact ⟨(0/1),(9087/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9463/10000)
  · exact ⟨(9087/10000),(9463/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9463/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg51 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 51 := by
  by_cases h0 : u ≤ (91/100)
  · exact ⟨(0/1),(91/100),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (592/625)
  · exact ⟨(91/100),(592/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(592/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg52 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 52 := by
  by_cases h0 : u ≤ (9113/10000)
  · exact ⟨(0/1),(9113/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (237/250)
  · exact ⟨(9113/10000),(237/250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg53 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 53 := by
  by_cases h0 : u ≤ (73/80)
  · exact ⟨(0/1),(73/80),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (593/625)
  · exact ⟨(73/80),(593/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(593/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg54 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 54 := by
  by_cases h0 : u ≤ (9137/10000)
  · exact ⟨(0/1),(9137/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1187/1250)
  · exact ⟨(9137/10000),(1187/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1187/1250),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg55 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 55 := by
  by_cases h0 : u ≤ (2287/2500)
  · exact ⟨(0/1),(2287/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2287/2500),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg56 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 56 := by
  by_cases h0 : u ≤ (9159/10000)
  · exact ⟨(0/1),(9159/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9159/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg57 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 57 := by
  by_cases h0 : u ≤ (917/1000)
  · exact ⟨(0/1),(917/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(917/1000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg58 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 58 := by
  by_cases h0 : u ≤ (9181/10000)
  · exact ⟨(0/1),(9181/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9181/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg59 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 59 := by
  by_cases h0 : u ≤ (9191/10000)
  · exact ⟨(0/1),(9191/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9191/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg60 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 60 := by
  by_cases h0 : u ≤ (9201/10000)
  · exact ⟨(0/1),(9201/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9201/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg61 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 61 := by
  by_cases h0 : u ≤ (9211/10000)
  · exact ⟨(0/1),(9211/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9211/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg62 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 62 := by
  by_cases h0 : u ≤ (461/500)
  · exact ⟨(0/1),(461/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(461/500),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg63 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 63 := by
  by_cases h0 : u ≤ (9229/10000)
  · exact ⟨(0/1),(9229/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9229/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg64 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 64 := by
  by_cases h0 : u ≤ (4619/5000)
  · exact ⟨(0/1),(4619/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4619/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg65 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 65 := by
  by_cases h0 : u ≤ (9247/10000)
  · exact ⟨(0/1),(9247/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9247/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg66 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 66 := by
  by_cases h0 : u ≤ (1851/2000)
  · exact ⟨(0/1),(1851/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1851/2000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg67 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 67 := by
  by_cases h0 : u ≤ (9263/10000)
  · exact ⟨(0/1),(9263/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9263/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg68 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 68 := by
  by_cases h0 : u ≤ (9271/10000)
  · exact ⟨(0/1),(9271/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9271/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps1deg69 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) 69 := by
  by_cases h0 : u ≤ (9279/10000)
  · exact ⟨(0/1),(9279/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9279/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
theorem spectralEpsilonCover1 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) {i : ℕ}
    (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (383/85400) (221/34160) i := by
  interval_cases i
  · exact eps1deg2 u hl hh
  · exact eps1deg3 u hl hh
  · exact eps1deg4 u hl hh
  · exact eps1deg5 u hl hh
  · exact eps1deg6 u hl hh
  · exact eps1deg7 u hl hh
  · exact eps1deg8 u hl hh
  · exact eps1deg9 u hl hh
  · exact eps1deg10 u hl hh
  · exact eps1deg11 u hl hh
  · exact eps1deg12 u hl hh
  · exact eps1deg13 u hl hh
  · exact eps1deg14 u hl hh
  · exact eps1deg15 u hl hh
  · exact eps1deg16 u hl hh
  · exact eps1deg17 u hl hh
  · exact eps1deg18 u hl hh
  · exact eps1deg19 u hl hh
  · exact eps1deg20 u hl hh
  · exact eps1deg21 u hl hh
  · exact eps1deg22 u hl hh
  · exact eps1deg23 u hl hh
  · exact eps1deg24 u hl hh
  · exact eps1deg25 u hl hh
  · exact eps1deg26 u hl hh
  · exact eps1deg27 u hl hh
  · exact eps1deg28 u hl hh
  · exact eps1deg29 u hl hh
  · exact eps1deg30 u hl hh
  · exact eps1deg31 u hl hh
  · exact eps1deg32 u hl hh
  · exact eps1deg33 u hl hh
  · exact eps1deg34 u hl hh
  · exact eps1deg35 u hl hh
  · exact eps1deg36 u hl hh
  · exact eps1deg37 u hl hh
  · exact eps1deg38 u hl hh
  · exact eps1deg39 u hl hh
  · exact eps1deg40 u hl hh
  · exact eps1deg41 u hl hh
  · exact eps1deg42 u hl hh
  · exact eps1deg43 u hl hh
  · exact eps1deg44 u hl hh
  · exact eps1deg45 u hl hh
  · exact eps1deg46 u hl hh
  · exact eps1deg47 u hl hh
  · exact eps1deg48 u hl hh
  · exact eps1deg49 u hl hh
  · exact eps1deg50 u hl hh
  · exact eps1deg51 u hl hh
  · exact eps1deg52 u hl hh
  · exact eps1deg53 u hl hh
  · exact eps1deg54 u hl hh
  · exact eps1deg55 u hl hh
  · exact eps1deg56 u hl hh
  · exact eps1deg57 u hl hh
  · exact eps1deg58 u hl hh
  · exact eps1deg59 u hl hh
  · exact eps1deg60 u hl hh
  · exact eps1deg61 u hl hh
  · exact eps1deg62 u hl hh
  · exact eps1deg63 u hl hh
  · exact eps1deg64 u hl hh
  · exact eps1deg65 u hl hh
  · exact eps1deg66 u hl hh
  · exact eps1deg67 u hl hh
  · exact eps1deg68 u hl hh
  · exact eps1deg69 u hl hh
#print axioms spectralEpsilonCover1
end HTTrees
