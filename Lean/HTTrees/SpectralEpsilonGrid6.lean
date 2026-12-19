module

public import HTTrees.SpectralEpsilonFast
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem eps6deg2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 2 := by
  by_cases h0 : u ≤ (2141/5000)
  · exact ⟨(0/1),(2141/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4967/10000)
  · exact ⟨(2141/5000),(4967/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (5483/10000)
  · exact ⟨(4967/10000),(5483/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3043/5000)
  · exact ⟨(5483/10000),(3043/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7157/10000)
  · exact ⟨(3043/5000),(7157/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(7157/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 3 := by
  by_cases h0 : u ≤ (4841/10000)
  · exact ⟨(0/1),(4841/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (334/625)
  · exact ⟨(4841/10000),(334/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (5579/10000)
  · exact ⟨(334/625),(5579/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (143/250)
  · exact ⟨(5579/10000),(143/250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (727/1250)
  · exact ⟨(143/250),(727/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (368/625)
  · exact ⟨(727/1250),(368/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (743/1250)
  · exact ⟨(368/625),(743/1250),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (599/1000)
  · exact ⟨(743/1250),(599/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (6029/10000)
  · exact ⟨(599/1000),(6029/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (379/625)
  · exact ⟨(6029/10000),(379/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1219/2000)
  · exact ⟨(379/625),(1219/2000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (1531/2500)
  · exact ⟨(1219/2000),(1531/2500),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (6151/10000)
  · exact ⟨(1531/2500),(6151/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6177/10000)
  · exact ⟨(6151/10000),(6177/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (3101/5000)
  · exact ⟨(6177/10000),(3101/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (6227/10000)
  · exact ⟨(3101/5000),(6227/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (1563/2500)
  · exact ⟨(6227/10000),(1563/2500),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (3139/5000)
  · exact ⟨(1563/2500),(3139/5000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (3153/5000)
  · exact ⟨(3139/5000),(3153/5000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (1267/2000)
  · exact ⟨(3153/5000),(1267/2000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (6367/10000)
  · exact ⟨(1267/2000),(6367/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (6403/10000)
  · exact ⟨(6367/10000),(6403/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (1611/2500)
  · exact ⟨(6403/10000),(1611/2500),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (1623/2500)
  · exact ⟨(1611/2500),(1623/2500),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (131/200)
  · exact ⟨(1623/2500),(131/200),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (414/625)
  · exact ⟨(131/200),(414/625),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (6721/10000)
  · exact ⟨(414/625),(6721/10000),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (3429/5000)
  · exact ⟨(6721/10000),(3429/5000),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (1767/2500)
  · exact ⟨(3429/5000),(1767/2500),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (3717/5000)
  · exact ⟨(1767/2500),(3717/5000),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (2057/2500)
  · exact ⟨(3717/5000),(2057/2500),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2057/2500),(19/20),by norm_num,le_of_not_ge h30,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 4 := by
  by_cases h0 : u ≤ (5449/10000)
  · exact ⟨(0/1),(5449/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5977/10000)
  · exact ⟨(5449/10000),(5977/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (311/500)
  · exact ⟨(5977/10000),(311/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (6363/10000)
  · exact ⟨(311/500),(6363/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (3229/5000)
  · exact ⟨(6363/10000),(3229/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (6527/10000)
  · exact ⟨(3229/5000),(6527/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (6579/10000)
  · exact ⟨(6527/10000),(6579/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (331/500)
  · exact ⟨(6579/10000),(331/500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3327/5000)
  · exact ⟨(331/500),(3327/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (3341/5000)
  · exact ⟨(3327/5000),(3341/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (3353/5000)
  · exact ⟨(3341/5000),(3353/5000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (6727/10000)
  · exact ⟨(3353/5000),(6727/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (1349/2000)
  · exact ⟨(6727/10000),(1349/2000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6761/10000)
  · exact ⟨(1349/2000),(6761/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (847/1250)
  · exact ⟨(6761/10000),(847/1250),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (6789/10000)
  · exact ⟨(847/1250),(6789/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (6801/10000)
  · exact ⟨(6789/10000),(6801/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (1703/2500)
  · exact ⟨(6801/10000),(1703/2500),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (6823/10000)
  · exact ⟨(1703/2500),(6823/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (6833/10000)
  · exact ⟨(6823/10000),(6833/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (6843/10000)
  · exact ⟨(6833/10000),(6843/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (1713/2500)
  · exact ⟨(6843/10000),(1713/2500),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (6861/10000)
  · exact ⟨(1713/2500),(6861/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (687/1000)
  · exact ⟨(6861/10000),(687/1000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (3439/5000)
  · exact ⟨(687/1000),(3439/5000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (3443/5000)
  · exact ⟨(3439/5000),(3443/5000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (3447/5000)
  · exact ⟨(3443/5000),(3447/5000),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (3451/5000)
  · exact ⟨(3447/5000),(3451/5000),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (691/1000)
  · exact ⟨(3451/5000),(691/1000),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (3459/5000)
  · exact ⟨(691/1000),(3459/5000),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (3463/5000)
  · exact ⟨(3459/5000),(3463/5000),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h31 : u ≤ (3467/5000)
  · exact ⟨(3463/5000),(3467/5000),by norm_num,le_of_not_ge h30,h31,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h32 : u ≤ (3471/5000)
  · exact ⟨(3467/5000),(3471/5000),by norm_num,le_of_not_ge h31,h32,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h33 : u ≤ (139/200)
  · exact ⟨(3471/5000),(139/200),by norm_num,le_of_not_ge h32,h33,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h34 : u ≤ (6959/10000)
  · exact ⟨(139/200),(6959/10000),by norm_num,le_of_not_ge h33,h34,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h35 : u ≤ (871/1250)
  · exact ⟨(6959/10000),(871/1250),by norm_num,le_of_not_ge h34,h35,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h36 : u ≤ (6977/10000)
  · exact ⟨(871/1250),(6977/10000),by norm_num,le_of_not_ge h35,h36,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h37 : u ≤ (6987/10000)
  · exact ⟨(6977/10000),(6987/10000),by norm_num,le_of_not_ge h36,h37,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h38 : u ≤ (6997/10000)
  · exact ⟨(6987/10000),(6997/10000),by norm_num,le_of_not_ge h37,h38,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h39 : u ≤ (438/625)
  · exact ⟨(6997/10000),(438/625),by norm_num,le_of_not_ge h38,h39,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h40 : u ≤ (351/500)
  · exact ⟨(438/625),(351/500),by norm_num,le_of_not_ge h39,h40,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h41 : u ≤ (879/1250)
  · exact ⟨(351/500),(879/1250),by norm_num,le_of_not_ge h40,h41,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h42 : u ≤ (1409/2000)
  · exact ⟨(879/1250),(1409/2000),by norm_num,le_of_not_ge h41,h42,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h43 : u ≤ (353/500)
  · exact ⟨(1409/2000),(353/500),by norm_num,le_of_not_ge h42,h43,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h44 : u ≤ (1769/2500)
  · exact ⟨(353/500),(1769/2500),by norm_num,le_of_not_ge h43,h44,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h45 : u ≤ (3547/5000)
  · exact ⟨(1769/2500),(3547/5000),by norm_num,le_of_not_ge h44,h45,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h46 : u ≤ (1423/2000)
  · exact ⟨(3547/5000),(1423/2000),by norm_num,le_of_not_ge h45,h46,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h47 : u ≤ (7139/10000)
  · exact ⟨(1423/2000),(7139/10000),by norm_num,le_of_not_ge h46,h47,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h48 : u ≤ (7167/10000)
  · exact ⟨(7139/10000),(7167/10000),by norm_num,le_of_not_ge h47,h48,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h49 : u ≤ (18/25)
  · exact ⟨(7167/10000),(18/25),by norm_num,le_of_not_ge h48,h49,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h50 : u ≤ (181/250)
  · exact ⟨(18/25),(181/250),by norm_num,le_of_not_ge h49,h50,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h51 : u ≤ (7289/10000)
  · exact ⟨(181/250),(7289/10000),by norm_num,le_of_not_ge h50,h51,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h52 : u ≤ (919/1250)
  · exact ⟨(7289/10000),(919/1250),by norm_num,le_of_not_ge h51,h52,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h53 : u ≤ (7437/10000)
  · exact ⟨(919/1250),(7437/10000),by norm_num,le_of_not_ge h52,h53,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h54 : u ≤ (1889/2500)
  · exact ⟨(7437/10000),(1889/2500),by norm_num,le_of_not_ge h53,h54,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h55 : u ≤ (7737/10000)
  · exact ⟨(1889/2500),(7737/10000),by norm_num,le_of_not_ge h54,h55,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h56 : u ≤ (4023/5000)
  · exact ⟨(7737/10000),(4023/5000),by norm_num,le_of_not_ge h55,h56,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h57 : u ≤ (8689/10000)
  · exact ⟨(4023/5000),(8689/10000),by norm_num,le_of_not_ge h56,h57,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8689/10000),(19/20),by norm_num,le_of_not_ge h57,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg5 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 5 := by
  by_cases h0 : u ≤ (297/500)
  · exact ⟨(0/1),(297/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (6507/10000)
  · exact ⟨(297/500),(6507/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (271/400)
  · exact ⟨(6507/10000),(271/400),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3469/5000)
  · exact ⟨(271/400),(3469/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7051/10000)
  · exact ⟨(3469/5000),(7051/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (7137/10000)
  · exact ⟨(7051/10000),(7137/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (3603/5000)
  · exact ⟨(7137/10000),(3603/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1453/2000)
  · exact ⟨(3603/5000),(1453/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (7317/10000)
  · exact ⟨(1453/2000),(7317/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (1473/2000)
  · exact ⟨(7317/10000),(1473/2000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (741/1000)
  · exact ⟨(1473/2000),(741/1000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (3727/5000)
  · exact ⟨(741/1000),(3727/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (7499/10000)
  · exact ⟨(3727/5000),(7499/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (3773/5000)
  · exact ⟨(7499/10000),(3773/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (1899/2500)
  · exact ⟨(3773/5000),(1899/2500),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1913/2500)
  · exact ⟨(1899/2500),(1913/2500),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (7717/10000)
  · exact ⟨(1913/2500),(7717/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (1559/2000)
  · exact ⟨(7717/10000),(1559/2000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (1579/2000)
  · exact ⟨(1559/2000),(1579/2000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (8031/10000)
  · exact ⟨(1579/2000),(8031/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (4117/5000)
  · exact ⟨(8031/10000),(4117/5000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (1073/1250)
  · exact ⟨(4117/5000),(1073/1250),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (9363/10000)
  · exact ⟨(1073/1250),(9363/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9363/10000),(19/20),by norm_num,le_of_not_ge h22,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 6 := by
  by_cases h0 : u ≤ (3167/5000)
  · exact ⟨(0/1),(3167/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (6933/10000)
  · exact ⟨(3167/5000),(6933/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (361/500)
  · exact ⟨(6933/10000),(361/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (7399/10000)
  · exact ⟨(361/500),(7399/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (941/1250)
  · exact ⟨(7399/10000),(941/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (763/1000)
  · exact ⟨(941/1250),(763/1000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (7717/10000)
  · exact ⟨(763/1000),(7717/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (7797/10000)
  · exact ⟨(7717/10000),(7797/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3937/5000)
  · exact ⟨(7797/10000),(3937/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7953/10000)
  · exact ⟨(3937/5000),(7953/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (4019/5000)
  · exact ⟨(7953/10000),(4019/5000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (1017/1250)
  · exact ⟨(4019/5000),(1017/1250),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (516/625)
  · exact ⟨(1017/1250),(516/625),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (4209/5000)
  · exact ⟨(516/625),(4209/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (4333/5000)
  · exact ⟨(4209/5000),(4333/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1141/1250)
  · exact ⟨(4333/5000),(1141/1250),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1141/1250),(19/20),by norm_num,le_of_not_ge h15,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg7 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 7 := by
  by_cases h0 : u ≤ (1331/2000)
  · exact ⟨(0/1),(1331/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1819/2500)
  · exact ⟨(1331/2000),(1819/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (303/400)
  · exact ⟨(1819/2500),(303/400),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1941/2500)
  · exact ⟨(303/400),(1941/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7903/10000)
  · exact ⟨(1941/2500),(7903/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (501/625)
  · exact ⟨(7903/10000),(501/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8117/10000)
  · exact ⟨(501/625),(8117/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1643/2000)
  · exact ⟨(8117/10000),(1643/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8317/10000)
  · exact ⟨(1643/2000),(8317/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (527/625)
  · exact ⟨(8317/10000),(527/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (343/400)
  · exact ⟨(527/625),(343/400),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (351/400)
  · exact ⟨(343/400),(351/400),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (2277/2500)
  · exact ⟨(351/400),(2277/2500),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2277/2500),(19/20),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg8 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 8 := by
  by_cases h0 : u ≤ (1729/2500)
  · exact ⟨(0/1),(1729/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1887/2500)
  · exact ⟨(1729/2500),(1887/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7851/10000)
  · exact ⟨(1887/2500),(7851/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4021/5000)
  · exact ⟨(7851/10000),(4021/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8183/10000)
  · exact ⟨(4021/5000),(8183/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (83/100)
  · exact ⟨(8183/10000),(83/100),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8407/10000)
  · exact ⟨(83/100),(8407/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1703/2000)
  · exact ⟨(8407/10000),(1703/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8633/10000)
  · exact ⟨(1703/2000),(8633/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4389/5000)
  · exact ⟨(8633/10000),(4389/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (449/500)
  · exact ⟨(4389/5000),(449/500),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (4663/5000)
  · exact ⟨(449/500),(4663/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4663/5000),(19/20),by norm_num,le_of_not_ge h11,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg9 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 9 := by
  by_cases h0 : u ≤ (7133/10000)
  · exact ⟨(0/1),(7133/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7769/10000)
  · exact ⟨(7133/10000),(7769/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (807/1000)
  · exact ⟨(7769/10000),(807/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4129/5000)
  · exact ⟨(807/1000),(4129/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8397/10000)
  · exact ⟨(4129/5000),(8397/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8513/10000)
  · exact ⟨(8397/10000),(8513/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8621/10000)
  · exact ⟨(8513/10000),(8621/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8731/10000)
  · exact ⟨(8621/10000),(8731/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8857/10000)
  · exact ⟨(8731/10000),(8857/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9019/10000)
  · exact ⟨(8857/10000),(9019/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (9269/10000)
  · exact ⟨(9019/10000),(9269/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9269/10000),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg10 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 10 := by
  by_cases h0 : u ≤ (1463/2000)
  · exact ⟨(0/1),(1463/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (497/625)
  · exact ⟨(1463/2000),(497/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1031/1250)
  · exact ⟨(497/625),(1031/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8431/10000)
  · exact ⟨(1031/1250),(8431/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1713/2000)
  · exact ⟨(8431/10000),(1713/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8677/10000)
  · exact ⟨(1713/2000),(8677/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4391/5000)
  · exact ⟨(8677/10000),(4391/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (889/1000)
  · exact ⟨(4391/5000),(889/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1127/1250)
  · exact ⟨(889/1000),(1127/1250),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (574/625)
  · exact ⟨(1127/1250),(574/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (9461/10000)
  · exact ⟨(574/625),(9461/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9461/10000),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg11 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 11 := by
  by_cases h0 : u ≤ (467/625)
  · exact ⟨(0/1),(467/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1621/2000)
  · exact ⟨(467/625),(1621/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4197/5000)
  · exact ⟨(1621/2000),(4197/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (857/1000)
  · exact ⟨(4197/5000),(857/1000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4349/5000)
  · exact ⟨(857/1000),(4349/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1761/2000)
  · exact ⟨(4349/5000),(1761/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1113/1250)
  · exact ⟨(1761/2000),(1113/1250),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9007/10000)
  · exact ⟨(1113/1250),(9007/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9127/10000)
  · exact ⟨(9007/10000),(9127/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (929/1000)
  · exact ⟨(9127/10000),(929/1000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(929/1000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg12 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 12 := by
  by_cases h0 : u ≤ (7609/10000)
  · exact ⟨(0/1),(7609/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2059/2500)
  · exact ⟨(7609/10000),(2059/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2129/2500)
  · exact ⟨(2059/2500),(2129/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1737/2000)
  · exact ⟨(2129/2500),(1737/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8807/10000)
  · exact ⟨(1737/2000),(8807/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8907/10000)
  · exact ⟨(8807/10000),(8907/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9/10)
  · exact ⟨(8907/10000),(9/10),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1137/1250)
  · exact ⟨(9/10),(1137/1250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1151/1250)
  · exact ⟨(1137/1250),(1151/1250),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (117/125)
  · exact ⟨(1151/1250),(117/125),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(117/125),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg13 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 13 := by
  by_cases h0 : u ≤ (7729/10000)
  · exact ⟨(0/1),(7729/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2087/2500)
  · exact ⟨(7729/10000),(2087/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (431/500)
  · exact ⟨(2087/2500),(431/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8781/10000)
  · exact ⟨(431/500),(8781/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (556/625)
  · exact ⟨(8781/10000),(556/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (899/1000)
  · exact ⟨(556/625),(899/1000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2269/2500)
  · exact ⟨(899/1000),(2269/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2291/2500)
  · exact ⟨(2269/2500),(2291/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4633/5000)
  · exact ⟨(2291/2500),(4633/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4701/5000)
  · exact ⟨(4633/5000),(4701/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4701/5000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg14 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 14 := by
  by_cases h0 : u ≤ (1959/2500)
  · exact ⟨(0/1),(1959/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4223/5000)
  · exact ⟨(1959/2500),(4223/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8709/10000)
  · exact ⟨(4223/5000),(8709/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8863/10000)
  · exact ⟨(8709/10000),(8863/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8971/10000)
  · exact ⟨(8863/10000),(8971/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9059/10000)
  · exact ⟨(8971/10000),(9059/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4569/5000)
  · exact ⟨(9059/10000),(4569/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4609/5000)
  · exact ⟨(4569/5000),(4609/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9309/10000)
  · exact ⟨(4609/5000),(9309/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2357/2500)
  · exact ⟨(9309/10000),(2357/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2357/2500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg15 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 15 := by
  by_cases h0 : u ≤ (7931/10000)
  · exact ⟨(0/1),(7931/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2133/2500)
  · exact ⟨(7931/10000),(2133/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4393/5000)
  · exact ⟨(2133/2500),(4393/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8933/10000)
  · exact ⟨(4393/5000),(8933/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1807/2000)
  · exact ⟨(8933/10000),(1807/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9117/10000)
  · exact ⟨(1807/2000),(9117/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (919/1000)
  · exact ⟨(9117/10000),(919/1000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9263/10000)
  · exact ⟨(919/1000),(9263/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (584/625)
  · exact ⟨(9263/10000),(584/625),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9447/10000)
  · exact ⟨(584/625),(9447/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9447/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg16 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 16 := by
  by_cases h0 : u ≤ (8017/10000)
  · exact ⟨(0/1),(8017/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (538/625)
  · exact ⟨(8017/10000),(538/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4427/5000)
  · exact ⟨(538/625),(4427/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4497/5000)
  · exact ⟨(4427/5000),(4497/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (909/1000)
  · exact ⟨(4497/5000),(909/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4583/5000)
  · exact ⟨(909/1000),(4583/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9233/10000)
  · exact ⟨(4583/5000),(9233/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4649/5000)
  · exact ⟨(9233/10000),(4649/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9369/10000)
  · exact ⟨(4649/5000),(9369/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9457/10000)
  · exact ⟨(9369/10000),(9457/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9457/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg17 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 17 := by
  by_cases h0 : u ≤ (1619/2000)
  · exact ⟨(0/1),(1619/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8677/10000)
  · exact ⟨(1619/2000),(8677/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4457/5000)
  · exact ⟨(8677/10000),(4457/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9047/10000)
  · exact ⟨(4457/5000),(9047/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4569/5000)
  · exact ⟨(9047/10000),(4569/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1151/1250)
  · exact ⟨(4569/5000),(1151/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9269/10000)
  · exact ⟨(1151/1250),(9269/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (583/625)
  · exact ⟨(9269/10000),(583/625),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (939/1000)
  · exact ⟨(583/625),(939/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (1183/1250)
  · exact ⟨(939/1000),(1183/1250),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1183/1250),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg18 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 18 := by
  by_cases h0 : u ≤ (4083/5000)
  · exact ⟨(0/1),(4083/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4369/5000)
  · exact ⟨(4083/5000),(4369/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8967/10000)
  · exact ⟨(4369/5000),(8967/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4547/5000)
  · exact ⟨(8967/10000),(4547/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9179/10000)
  · exact ⟨(4547/5000),(9179/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1849/2000)
  · exact ⟨(9179/10000),(1849/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9301/10000)
  · exact ⟨(1849/2000),(9301/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4677/5000)
  · exact ⟨(9301/10000),(4677/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9409/10000)
  · exact ⟨(4677/5000),(9409/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (592/625)
  · exact ⟨(9409/10000),(592/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(592/625),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg19 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 19 := by
  by_cases h0 : u ≤ (1029/1250)
  · exact ⟨(0/1),(1029/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8793/10000)
  · exact ⟨(1029/1250),(8793/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1803/2000)
  · exact ⟨(8793/10000),(1803/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (571/625)
  · exact ⟨(1803/2000),(571/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (576/625)
  · exact ⟨(571/625),(576/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9277/10000)
  · exact ⟨(576/625),(9277/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (583/625)
  · exact ⟨(9277/10000),(583/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (15/16)
  · exact ⟨(583/625),(15/16),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9423/10000)
  · exact ⟨(15/16),(9423/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2369/2500)
  · exact ⟨(9423/10000),(2369/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2369/2500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg20 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 20 := by
  by_cases h0 : u ≤ (8291/10000)
  · exact ⟨(0/1),(8291/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8843/10000)
  · exact ⟨(8291/10000),(8843/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9057/10000)
  · exact ⟨(8843/10000),(9057/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9173/10000)
  · exact ⟨(9057/10000),(9173/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9249/10000)
  · exact ⟨(9173/10000),(9249/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4653/5000)
  · exact ⟨(9249/10000),(4653/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9353/10000)
  · exact ⟨(4653/5000),(9353/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2349/2500)
  · exact ⟨(9353/10000),(2349/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4719/5000)
  · exact ⟨(2349/2500),(4719/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9483/10000)
  · exact ⟨(4719/5000),(9483/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9483/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg21 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 21 := by
  by_cases h0 : u ≤ (8347/10000)
  · exact ⟨(0/1),(8347/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8889/10000)
  · exact ⟨(8347/10000),(8889/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1137/1250)
  · exact ⟨(8889/10000),(1137/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9207/10000)
  · exact ⟨(1137/1250),(9207/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9279/10000)
  · exact ⟨(9207/10000),(9279/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2333/2500)
  · exact ⟨(9279/10000),(2333/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (15/16)
  · exact ⟨(2333/2500),(15/16),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9413/10000)
  · exact ⟨(15/16),(9413/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (189/200)
  · exact ⟨(9413/10000),(189/200),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (593/625)
  · exact ⟨(189/200),(593/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(593/625),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg22 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 22 := by
  by_cases h0 : u ≤ (4199/5000)
  · exact ⟨(0/1),(4199/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (893/1000)
  · exact ⟨(4199/5000),(893/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9131/10000)
  · exact ⟨(893/1000),(9131/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9237/10000)
  · exact ⟨(9131/10000),(9237/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1861/2000)
  · exact ⟨(9237/10000),(1861/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1871/2000)
  · exact ⟨(1861/2000),(1871/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1879/2000)
  · exact ⟨(1871/2000),(1879/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9429/10000)
  · exact ⟨(1879/2000),(9429/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9461/10000)
  · exact ⟨(9429/10000),(9461/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9493/10000)
  · exact ⟨(9461/10000),(9493/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9493/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg23 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 23 := by
  by_cases h0 : u ≤ (4223/5000)
  · exact ⟨(0/1),(4223/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8969/10000)
  · exact ⟨(4223/5000),(8969/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2291/2500)
  · exact ⟨(8969/10000),(2291/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4633/5000)
  · exact ⟨(2291/2500),(4633/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (933/1000)
  · exact ⟨(4633/5000),(933/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (586/625)
  · exact ⟨(933/1000),(586/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2353/2500)
  · exact ⟨(586/625),(2353/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9443/10000)
  · exact ⟨(2353/2500),(9443/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9471/10000)
  · exact ⟨(9443/10000),(9471/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9499/10000)
  · exact ⟨(9471/10000),(9499/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9499/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg24 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 24 := by
  by_cases h0 : u ≤ (849/1000)
  · exact ⟨(0/1),(849/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2251/2500)
  · exact ⟨(849/1000),(2251/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9193/10000)
  · exact ⟨(2251/2500),(9193/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9291/10000)
  · exact ⟨(9193/10000),(9291/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1169/1250)
  · exact ⟨(9291/10000),(1169/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1879/2000)
  · exact ⟨(1169/1250),(1879/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9429/10000)
  · exact ⟨(1879/2000),(9429/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9457/10000)
  · exact ⟨(9429/10000),(9457/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4741/5000)
  · exact ⟨(9457/10000),(4741/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4741/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg25 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 25 := by
  by_cases h0 : u ≤ (8531/10000)
  · exact ⟨(0/1),(8531/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9037/10000)
  · exact ⟨(8531/10000),(9037/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (461/500)
  · exact ⟨(9037/10000),(461/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4657/5000)
  · exact ⟨(461/500),(4657/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2343/2500)
  · exact ⟨(4657/5000),(2343/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9413/10000)
  · exact ⟨(2343/2500),(9413/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2361/2500)
  · exact ⟨(9413/10000),(2361/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9469/10000)
  · exact ⟨(2361/2500),(9469/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9491/10000)
  · exact ⟨(9469/10000),(9491/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9491/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg26 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 26 := by
  by_cases h0 : u ≤ (857/1000)
  · exact ⟨(0/1),(857/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9067/10000)
  · exact ⟨(857/1000),(9067/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1849/2000)
  · exact ⟨(9067/10000),(1849/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1867/2000)
  · exact ⟨(1849/2000),(1867/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (939/1000)
  · exact ⟨(1867/2000),(939/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2357/2500)
  · exact ⟨(939/1000),(2357/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9457/10000)
  · exact ⟨(2357/2500),(9457/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (237/250)
  · exact ⟨(9457/10000),(237/250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg27 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 27 := by
  by_cases h0 : u ≤ (8607/10000)
  · exact ⟨(0/1),(8607/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1137/1250)
  · exact ⟨(8607/10000),(1137/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9269/10000)
  · exact ⟨(1137/1250),(9269/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2339/2500)
  · exact ⟨(9269/10000),(2339/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (588/625)
  · exact ⟨(2339/2500),(588/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2361/2500)
  · exact ⟨(588/625),(2361/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9471/10000)
  · exact ⟨(2361/2500),(9471/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2373/2500)
  · exact ⟨(9471/10000),(2373/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2373/2500),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg28 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 28 := by
  by_cases h0 : u ≤ (8641/10000)
  · exact ⟨(0/1),(8641/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4561/5000)
  · exact ⟨(8641/10000),(4561/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (929/1000)
  · exact ⟨(4561/5000),(929/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4687/5000)
  · exact ⟨(929/1000),(4687/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (589/625)
  · exact ⟨(4687/5000),(589/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4729/5000)
  · exact ⟨(589/625),(4729/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9483/10000)
  · exact ⟨(4729/5000),(9483/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9483/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg29 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 29 := by
  by_cases h0 : u ≤ (4337/5000)
  · exact ⟨(0/1),(4337/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9147/10000)
  · exact ⟨(4337/5000),(9147/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9311/10000)
  · exact ⟨(9147/10000),(9311/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9391/10000)
  · exact ⟨(9311/10000),(9391/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9439/10000)
  · exact ⟨(9391/10000),(9439/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9471/10000)
  · exact ⟨(9439/10000),(9471/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4747/5000)
  · exact ⟨(9471/10000),(4747/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg30 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 30 := by
  by_cases h0 : u ≤ (1741/2000)
  · exact ⟨(0/1),(1741/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (917/1000)
  · exact ⟨(1741/2000),(917/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9329/10000)
  · exact ⟨(917/1000),(9329/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9407/10000)
  · exact ⟨(9329/10000),(9407/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9453/10000)
  · exact ⟨(9407/10000),(9453/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9483/10000)
  · exact ⟨(9453/10000),(9483/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9483/10000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg31 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 31 := by
  by_cases h0 : u ≤ (4367/5000)
  · exact ⟨(0/1),(4367/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1149/1250)
  · exact ⟨(4367/5000),(1149/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9347/10000)
  · exact ⟨(1149/1250),(9347/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4711/5000)
  · exact ⟨(9347/10000),(4711/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4733/5000)
  · exact ⟨(4711/5000),(4733/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4747/5000)
  · exact ⟨(4733/5000),(4747/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg32 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 32 := by
  by_cases h0 : u ≤ (4381/5000)
  · exact ⟨(0/1),(4381/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9213/10000)
  · exact ⟨(4381/5000),(9213/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2341/2500)
  · exact ⟨(9213/10000),(2341/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2359/2500)
  · exact ⟨(2341/2500),(2359/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4739/5000)
  · exact ⟨(2359/2500),(4739/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4739/5000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg33 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 33 := by
  by_cases h0 : u ≤ (2197/2500)
  · exact ⟨(0/1),(2197/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (577/625)
  · exact ⟨(2197/2500),(577/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (469/500)
  · exact ⟨(577/625),(469/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (189/200)
  · exact ⟨(469/500),(189/200),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (949/1000)
  · exact ⟨(189/200),(949/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(949/1000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg34 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 34 := by
  by_cases h0 : u ≤ (8813/10000)
  · exact ⟨(0/1),(8813/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9251/10000)
  · exact ⟨(8813/10000),(9251/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1879/2000)
  · exact ⟨(9251/10000),(1879/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9463/10000)
  · exact ⟨(1879/2000),(9463/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9463/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg35 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 35 := by
  by_cases h0 : u ≤ (8837/10000)
  · exact ⟨(0/1),(8837/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2317/2500)
  · exact ⟨(8837/10000),(2317/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9409/10000)
  · exact ⟨(2317/2500),(9409/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (379/400)
  · exact ⟨(9409/10000),(379/400),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(379/400),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg36 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 36 := by
  by_cases h0 : u ≤ (8859/10000)
  · exact ⟨(0/1),(8859/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2321/2500)
  · exact ⟨(8859/10000),(2321/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4711/5000)
  · exact ⟨(2321/2500),(4711/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4743/5000)
  · exact ⟨(4711/5000),(4743/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4743/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg37 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 37 := by
  by_cases h0 : u ≤ (8881/10000)
  · exact ⟨(0/1),(8881/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (93/100)
  · exact ⟨(8881/10000),(93/100),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4717/5000)
  · exact ⟨(93/100),(4717/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1187/1250)
  · exact ⟨(4717/5000),(1187/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1187/1250),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg38 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 38 := by
  by_cases h0 : u ≤ (4451/5000)
  · exact ⟨(0/1),(4451/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1863/2000)
  · exact ⟨(4451/5000),(1863/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4723/5000)
  · exact ⟨(1863/2000),(4723/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4723/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg39 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 39 := by
  by_cases h0 : u ≤ (4461/5000)
  · exact ⟨(0/1),(4461/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9329/10000)
  · exact ⟨(4461/5000),(9329/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4729/5000)
  · exact ⟨(9329/10000),(4729/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4729/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg40 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 40 := by
  by_cases h0 : u ≤ (8941/10000)
  · exact ⟨(0/1),(8941/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9343/10000)
  · exact ⟨(8941/10000),(9343/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9469/10000)
  · exact ⟨(9343/10000),(9469/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9469/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg41 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 41 := by
  by_cases h0 : u ≤ (8959/10000)
  · exact ⟨(0/1),(8959/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2339/2500)
  · exact ⟨(8959/10000),(2339/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9479/10000)
  · exact ⟨(2339/2500),(9479/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9479/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg42 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 42 := by
  by_cases h0 : u ≤ (8977/10000)
  · exact ⟨(0/1),(8977/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1171/1250)
  · exact ⟨(8977/10000),(1171/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9489/10000)
  · exact ⟨(1171/1250),(9489/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9489/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg43 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 43 := by
  by_cases h0 : u ≤ (4497/5000)
  · exact ⟨(0/1),(4497/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (469/500)
  · exact ⟨(4497/5000),(469/500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4749/5000)
  · exact ⟨(469/500),(4749/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4749/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg44 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 44 := by
  by_cases h0 : u ≤ (901/1000)
  · exact ⟨(0/1),(901/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (587/625)
  · exact ⟨(901/1000),(587/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(587/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg45 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 45 := by
  by_cases h0 : u ≤ (4513/5000)
  · exact ⟨(0/1),(4513/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9403/10000)
  · exact ⟨(4513/5000),(9403/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9403/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg46 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 46 := by
  by_cases h0 : u ≤ (9041/10000)
  · exact ⟨(0/1),(9041/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9413/10000)
  · exact ⟨(9041/10000),(9413/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9413/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg47 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 47 := by
  by_cases h0 : u ≤ (566/625)
  · exact ⟨(0/1),(566/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (589/625)
  · exact ⟨(566/625),(589/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(589/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg48 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 48 := by
  by_cases h0 : u ≤ (907/1000)
  · exact ⟨(0/1),(907/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9433/10000)
  · exact ⟨(907/1000),(9433/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9433/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg49 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 49 := by
  by_cases h0 : u ≤ (2271/2500)
  · exact ⟨(0/1),(2271/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9443/10000)
  · exact ⟨(2271/2500),(9443/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9443/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg50 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 50 := by
  by_cases h0 : u ≤ (9097/10000)
  · exact ⟨(0/1),(9097/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2363/2500)
  · exact ⟨(9097/10000),(2363/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2363/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg51 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 51 := by
  by_cases h0 : u ≤ (911/1000)
  · exact ⟨(0/1),(911/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9461/10000)
  · exact ⟨(911/1000),(9461/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9461/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg52 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 52 := by
  by_cases h0 : u ≤ (4561/5000)
  · exact ⟨(0/1),(4561/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9469/10000)
  · exact ⟨(4561/5000),(9469/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9469/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg53 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 53 := by
  by_cases h0 : u ≤ (4567/5000)
  · exact ⟨(0/1),(4567/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9477/10000)
  · exact ⟨(4567/5000),(9477/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9477/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg54 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 54 := by
  by_cases h0 : u ≤ (4573/5000)
  · exact ⟨(0/1),(4573/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1897/2000)
  · exact ⟨(4573/5000),(1897/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1897/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg55 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 55 := by
  by_cases h0 : u ≤ (9157/10000)
  · exact ⟨(0/1),(9157/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9493/10000)
  · exact ⟨(9157/10000),(9493/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9493/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg56 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 56 := by
  by_cases h0 : u ≤ (573/625)
  · exact ⟨(0/1),(573/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(573/625),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg57 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 57 := by
  by_cases h0 : u ≤ (9179/10000)
  · exact ⟨(0/1),(9179/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9179/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg58 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 58 := by
  by_cases h0 : u ≤ (9189/10000)
  · exact ⟨(0/1),(9189/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9189/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg59 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 59 := by
  by_cases h0 : u ≤ (9199/10000)
  · exact ⟨(0/1),(9199/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9199/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg60 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 60 := by
  by_cases h0 : u ≤ (9209/10000)
  · exact ⟨(0/1),(9209/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9209/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg61 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 61 := by
  by_cases h0 : u ≤ (9219/10000)
  · exact ⟨(0/1),(9219/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9219/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg62 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 62 := by
  by_cases h0 : u ≤ (2307/2500)
  · exact ⟨(0/1),(2307/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2307/2500),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg63 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 63 := by
  by_cases h0 : u ≤ (9237/10000)
  · exact ⟨(0/1),(9237/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9237/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg64 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 64 := by
  by_cases h0 : u ≤ (4623/5000)
  · exact ⟨(0/1),(4623/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4623/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg65 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 65 := by
  by_cases h0 : u ≤ (1851/2000)
  · exact ⟨(0/1),(1851/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1851/2000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg66 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 66 := by
  by_cases h0 : u ≤ (9263/10000)
  · exact ⟨(0/1),(9263/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9263/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg67 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 67 := by
  by_cases h0 : u ≤ (1159/1250)
  · exact ⟨(0/1),(1159/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1159/1250),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg68 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 68 := by
  by_cases h0 : u ≤ (116/125)
  · exact ⟨(0/1),(116/125),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(116/125),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps6deg69 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) 69 := by
  by_cases h0 : u ≤ (1161/1250)
  · exact ⟨(0/1),(1161/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1161/1250),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
theorem spectralEpsilonCover6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) {i : ℕ}
    (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (2461/170800) (1/61) i := by
  interval_cases i
  · exact eps6deg2 u hl hh
  · exact eps6deg3 u hl hh
  · exact eps6deg4 u hl hh
  · exact eps6deg5 u hl hh
  · exact eps6deg6 u hl hh
  · exact eps6deg7 u hl hh
  · exact eps6deg8 u hl hh
  · exact eps6deg9 u hl hh
  · exact eps6deg10 u hl hh
  · exact eps6deg11 u hl hh
  · exact eps6deg12 u hl hh
  · exact eps6deg13 u hl hh
  · exact eps6deg14 u hl hh
  · exact eps6deg15 u hl hh
  · exact eps6deg16 u hl hh
  · exact eps6deg17 u hl hh
  · exact eps6deg18 u hl hh
  · exact eps6deg19 u hl hh
  · exact eps6deg20 u hl hh
  · exact eps6deg21 u hl hh
  · exact eps6deg22 u hl hh
  · exact eps6deg23 u hl hh
  · exact eps6deg24 u hl hh
  · exact eps6deg25 u hl hh
  · exact eps6deg26 u hl hh
  · exact eps6deg27 u hl hh
  · exact eps6deg28 u hl hh
  · exact eps6deg29 u hl hh
  · exact eps6deg30 u hl hh
  · exact eps6deg31 u hl hh
  · exact eps6deg32 u hl hh
  · exact eps6deg33 u hl hh
  · exact eps6deg34 u hl hh
  · exact eps6deg35 u hl hh
  · exact eps6deg36 u hl hh
  · exact eps6deg37 u hl hh
  · exact eps6deg38 u hl hh
  · exact eps6deg39 u hl hh
  · exact eps6deg40 u hl hh
  · exact eps6deg41 u hl hh
  · exact eps6deg42 u hl hh
  · exact eps6deg43 u hl hh
  · exact eps6deg44 u hl hh
  · exact eps6deg45 u hl hh
  · exact eps6deg46 u hl hh
  · exact eps6deg47 u hl hh
  · exact eps6deg48 u hl hh
  · exact eps6deg49 u hl hh
  · exact eps6deg50 u hl hh
  · exact eps6deg51 u hl hh
  · exact eps6deg52 u hl hh
  · exact eps6deg53 u hl hh
  · exact eps6deg54 u hl hh
  · exact eps6deg55 u hl hh
  · exact eps6deg56 u hl hh
  · exact eps6deg57 u hl hh
  · exact eps6deg58 u hl hh
  · exact eps6deg59 u hl hh
  · exact eps6deg60 u hl hh
  · exact eps6deg61 u hl hh
  · exact eps6deg62 u hl hh
  · exact eps6deg63 u hl hh
  · exact eps6deg64 u hl hh
  · exact eps6deg65 u hl hh
  · exact eps6deg66 u hl hh
  · exact eps6deg67 u hl hh
  · exact eps6deg68 u hl hh
  · exact eps6deg69 u hl hh
#print axioms spectralEpsilonCover6
end HTTrees
