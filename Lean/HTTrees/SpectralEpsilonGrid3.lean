module

public import HTTrees.SpectralEpsilonFast
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem eps3deg2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 2 := by
  by_cases h0 : u ≤ (4307/10000)
  · exact ⟨(0/1),(4307/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5007/10000)
  · exact ⟨(4307/10000),(5007/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (111/200)
  · exact ⟨(5007/10000),(111/200),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (777/1250)
  · exact ⟨(111/200),(777/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7507/10000)
  · exact ⟨(777/1250),(7507/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(7507/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 3 := by
  by_cases h0 : u ≤ (121/250)
  · exact ⟨(0/1),(121/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2673/5000)
  · exact ⟨(121/250),(2673/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (349/625)
  · exact ⟨(2673/5000),(349/625),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (5729/10000)
  · exact ⟨(349/625),(5729/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (5829/10000)
  · exact ⟨(5729/10000),(5829/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1181/2000)
  · exact ⟨(5829/10000),(1181/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2983/5000)
  · exact ⟨(1181/2000),(2983/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (6017/10000)
  · exact ⟨(2983/5000),(6017/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3031/5000)
  · exact ⟨(6017/10000),(3031/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (6103/10000)
  · exact ⟨(3031/5000),(6103/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (6141/10000)
  · exact ⟨(6103/10000),(6141/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (6177/10000)
  · exact ⟨(6141/10000),(6177/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (6213/10000)
  · exact ⟨(6177/10000),(6213/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6249/10000)
  · exact ⟨(6213/10000),(6249/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (3143/5000)
  · exact ⟨(6249/10000),(3143/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (3163/5000)
  · exact ⟨(3143/5000),(3163/5000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (637/1000)
  · exact ⟨(3163/5000),(637/1000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6419/10000)
  · exact ⟨(637/1000),(6419/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (1619/2500)
  · exact ⟨(6419/10000),(1619/2500),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (1309/2000)
  · exact ⟨(1619/2500),(1309/2000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (6633/10000)
  · exact ⟨(1309/2000),(6633/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (6751/10000)
  · exact ⟨(6633/10000),(6751/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (6921/10000)
  · exact ⟨(6751/10000),(6921/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (1439/2000)
  · exact ⟨(6921/10000),(1439/2000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (7717/10000)
  · exact ⟨(1439/2000),(7717/10000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (363/400)
  · exact ⟨(7717/10000),(363/400),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(363/400),(19/20),by norm_num,le_of_not_ge h25,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 4 := by
  by_cases h0 : u ≤ (5433/10000)
  · exact ⟨(0/1),(5433/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2981/5000)
  · exact ⟨(5433/10000),(2981/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (3103/5000)
  · exact ⟨(2981/5000),(3103/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (127/200)
  · exact ⟨(3103/5000),(127/200),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (3223/5000)
  · exact ⟨(127/200),(3223/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1629/2500)
  · exact ⟨(3223/5000),(1629/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (6569/10000)
  · exact ⟨(1629/2500),(6569/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1653/2500)
  · exact ⟨(6569/10000),(1653/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (6647/10000)
  · exact ⟨(1653/2500),(6647/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (1669/2500)
  · exact ⟨(6647/10000),(1669/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (6701/10000)
  · exact ⟨(1669/2500),(6701/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (6723/10000)
  · exact ⟨(6701/10000),(6723/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (6743/10000)
  · exact ⟨(6723/10000),(6743/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6761/10000)
  · exact ⟨(6743/10000),(6761/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (3389/5000)
  · exact ⟨(6761/10000),(3389/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (6793/10000)
  · exact ⟨(3389/5000),(6793/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (6807/10000)
  · exact ⟨(6793/10000),(6807/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6821/10000)
  · exact ⟨(6807/10000),(6821/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (3417/5000)
  · exact ⟨(6821/10000),(3417/5000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (3423/5000)
  · exact ⟨(3417/5000),(3423/5000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (3429/5000)
  · exact ⟨(3423/5000),(3429/5000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (687/1000)
  · exact ⟨(3429/5000),(687/1000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (3441/5000)
  · exact ⟨(687/1000),(3441/5000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (3447/5000)
  · exact ⟨(3441/5000),(3447/5000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (3453/5000)
  · exact ⟨(3447/5000),(3453/5000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (3459/5000)
  · exact ⟨(3453/5000),(3459/5000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (693/1000)
  · exact ⟨(3459/5000),(693/1000),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (3471/5000)
  · exact ⟨(693/1000),(3471/5000),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (1391/2000)
  · exact ⟨(3471/5000),(1391/2000),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (871/1250)
  · exact ⟨(1391/2000),(871/1250),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (3491/5000)
  · exact ⟨(871/1250),(3491/5000),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h31 : u ≤ (6997/10000)
  · exact ⟨(3491/5000),(6997/10000),by norm_num,le_of_not_ge h30,h31,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h32 : u ≤ (7013/10000)
  · exact ⟨(6997/10000),(7013/10000),by norm_num,le_of_not_ge h31,h32,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h33 : u ≤ (7031/10000)
  · exact ⟨(7013/10000),(7031/10000),by norm_num,le_of_not_ge h32,h33,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h34 : u ≤ (141/200)
  · exact ⟨(7031/10000),(141/200),by norm_num,le_of_not_ge h33,h34,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h35 : u ≤ (442/625)
  · exact ⟨(141/200),(442/625),by norm_num,le_of_not_ge h34,h35,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h36 : u ≤ (7097/10000)
  · exact ⟨(442/625),(7097/10000),by norm_num,le_of_not_ge h35,h36,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h37 : u ≤ (57/80)
  · exact ⟨(7097/10000),(57/80),by norm_num,le_of_not_ge h36,h37,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h38 : u ≤ (3579/5000)
  · exact ⟨(57/80),(3579/5000),by norm_num,le_of_not_ge h37,h38,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h39 : u ≤ (3599/5000)
  · exact ⟨(3579/5000),(3599/5000),by norm_num,le_of_not_ge h38,h39,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h40 : u ≤ (7247/10000)
  · exact ⟨(3599/5000),(7247/10000),by norm_num,le_of_not_ge h39,h40,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h41 : u ≤ (7309/10000)
  · exact ⟨(7247/10000),(7309/10000),by norm_num,le_of_not_ge h40,h41,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h42 : u ≤ (739/1000)
  · exact ⟨(7309/10000),(739/1000),by norm_num,le_of_not_ge h41,h42,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h43 : u ≤ (7503/10000)
  · exact ⟨(739/1000),(7503/10000),by norm_num,le_of_not_ge h42,h43,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h44 : u ≤ (959/1250)
  · exact ⟨(7503/10000),(959/1250),by norm_num,le_of_not_ge h43,h44,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h45 : u ≤ (7953/10000)
  · exact ⟨(959/1250),(7953/10000),by norm_num,le_of_not_ge h44,h45,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h46 : u ≤ (8513/10000)
  · exact ⟨(7953/10000),(8513/10000),by norm_num,le_of_not_ge h45,h46,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8513/10000),(19/20),by norm_num,le_of_not_ge h46,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg5 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 5 := by
  by_cases h0 : u ≤ (2957/5000)
  · exact ⟨(0/1),(2957/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (6481/10000)
  · exact ⟨(2957/5000),(6481/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1687/2500)
  · exact ⟨(6481/10000),(1687/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (6911/10000)
  · exact ⟨(1687/2500),(6911/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (439/625)
  · exact ⟨(6911/10000),(439/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (711/1000)
  · exact ⟨(439/625),(711/1000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (359/500)
  · exact ⟨(711/1000),(359/500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (7239/10000)
  · exact ⟨(359/500),(7239/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1823/2500)
  · exact ⟨(7239/10000),(1823/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7341/10000)
  · exact ⟨(1823/2500),(7341/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (7387/10000)
  · exact ⟨(7341/10000),(7387/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (7433/10000)
  · exact ⟨(7387/10000),(7433/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (7479/10000)
  · exact ⟨(7433/10000),(7479/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (941/1250)
  · exact ⟨(7479/10000),(941/1250),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (7581/10000)
  · exact ⟨(941/1250),(7581/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (191/250)
  · exact ⟨(7581/10000),(191/250),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (7709/10000)
  · exact ⟨(191/250),(7709/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (3897/5000)
  · exact ⟨(7709/10000),(3897/5000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (494/625)
  · exact ⟨(3897/5000),(494/625),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (4029/5000)
  · exact ⟨(494/625),(4029/5000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (8297/10000)
  · exact ⟨(4029/5000),(8297/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (8737/10000)
  · exact ⟨(8297/10000),(8737/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8737/10000),(19/20),by norm_num,le_of_not_ge h21,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 6 := by
  by_cases h0 : u ≤ (6301/10000)
  · exact ⟨(0/1),(6301/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (6899/10000)
  · exact ⟨(6301/10000),(6899/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (3593/5000)
  · exact ⟨(6899/10000),(3593/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1473/2000)
  · exact ⟨(3593/5000),(1473/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (3747/5000)
  · exact ⟨(1473/2000),(3747/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (7597/10000)
  · exact ⟨(3747/5000),(7597/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1537/2000)
  · exact ⟨(7597/10000),(1537/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1553/2000)
  · exact ⟨(1537/2000),(1553/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3921/5000)
  · exact ⟨(1553/2000),(3921/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7921/10000)
  · exact ⟨(3921/5000),(7921/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (8007/10000)
  · exact ⟨(7921/10000),(8007/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (1621/2000)
  · exact ⟨(8007/10000),(1621/2000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (8227/10000)
  · exact ⟨(1621/2000),(8227/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (8391/10000)
  · exact ⟨(8227/10000),(8391/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (8643/10000)
  · exact ⟨(8391/10000),(8643/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1823/2000)
  · exact ⟨(8643/10000),(1823/2000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1823/2000),(19/20),by norm_num,le_of_not_ge h15,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg7 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 7 := by
  by_cases h0 : u ≤ (827/1250)
  · exact ⟨(0/1),(827/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1809/2500)
  · exact ⟨(827/1250),(1809/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (471/625)
  · exact ⟨(1809/2500),(471/625),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (309/400)
  · exact ⟨(471/625),(309/400),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (983/1250)
  · exact ⟨(309/400),(983/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3989/5000)
  · exact ⟨(983/1250),(3989/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (101/125)
  · exact ⟨(3989/5000),(101/125),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8179/10000)
  · exact ⟨(101/125),(8179/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4141/5000)
  · exact ⟨(8179/10000),(4141/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4199/5000)
  · exact ⟨(4141/5000),(4199/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (4271/5000)
  · exact ⟨(4199/5000),(4271/5000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (8743/10000)
  · exact ⟨(4271/5000),(8743/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (4539/5000)
  · exact ⟨(8743/10000),(4539/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4539/5000),(19/20),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg8 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 8 := by
  by_cases h0 : u ≤ (11/16)
  · exact ⟨(0/1),(11/16),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1877/2500)
  · exact ⟨(11/16),(1877/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1953/2500)
  · exact ⟨(1877/2500),(1953/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1601/2000)
  · exact ⟨(1953/2500),(1601/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2037/2500)
  · exact ⟨(1601/2000),(2037/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8267/10000)
  · exact ⟨(2037/2500),(8267/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8377/10000)
  · exact ⟨(8267/10000),(8377/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1061/1250)
  · exact ⟨(8377/10000),(1061/1250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8611/10000)
  · exact ⟨(1061/1250),(8611/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4381/5000)
  · exact ⟨(8611/10000),(4381/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (8977/10000)
  · exact ⟨(4381/5000),(8977/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (1871/2000)
  · exact ⟨(8977/10000),(1871/2000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1871/2000),(19/20),by norm_num,le_of_not_ge h11,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg9 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 9 := by
  by_cases h0 : u ≤ (7091/10000)
  · exact ⟨(0/1),(7091/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (773/1000)
  · exact ⟨(7091/10000),(773/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4017/5000)
  · exact ⟨(773/1000),(4017/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4113/5000)
  · exact ⟨(4017/5000),(4113/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8369/10000)
  · exact ⟨(4113/5000),(8369/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8489/10000)
  · exact ⟨(8369/10000),(8489/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4301/5000)
  · exact ⟨(8489/10000),(4301/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8719/10000)
  · exact ⟨(4301/5000),(8719/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1771/2000)
  · exact ⟨(8719/10000),(1771/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2259/2500)
  · exact ⟨(1771/2000),(2259/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (583/625)
  · exact ⟨(2259/2500),(583/625),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(583/625),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg10 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 10 := by
  by_cases h0 : u ≤ (291/400)
  · exact ⟨(0/1),(291/400),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1583/2000)
  · exact ⟨(291/400),(1583/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1643/2000)
  · exact ⟨(1583/2000),(1643/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8403/10000)
  · exact ⟨(1643/2000),(8403/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4271/5000)
  · exact ⟨(8403/10000),(4271/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (433/500)
  · exact ⟨(4271/5000),(433/500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2193/2500)
  · exact ⟨(433/500),(2193/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (889/1000)
  · exact ⟨(2193/2500),(889/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1129/1250)
  · exact ⟨(889/1000),(1129/1250),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (577/625)
  · exact ⟨(1129/1250),(577/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(577/625),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg11 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 11 := by
  by_cases h0 : u ≤ (3717/5000)
  · exact ⟨(0/1),(3717/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1009/1250)
  · exact ⟨(3717/5000),(1009/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4183/5000)
  · exact ⟨(1009/1250),(4183/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2137/2500)
  · exact ⟨(4183/5000),(2137/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8683/10000)
  · exact ⟨(2137/2500),(8683/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8797/10000)
  · exact ⟨(8683/10000),(8797/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4453/5000)
  · exact ⟨(8797/10000),(4453/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9023/10000)
  · exact ⟨(4453/5000),(9023/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9167/10000)
  · exact ⟨(9023/10000),(9167/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (469/500)
  · exact ⟨(9167/10000),(469/500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(469/500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg12 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 12 := by
  by_cases h0 : u ≤ (1893/2500)
  · exact ⟨(0/1),(1893/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1641/2000)
  · exact ⟨(1893/2500),(1641/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2123/2500)
  · exact ⟨(1641/2000),(2123/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2167/2500)
  · exact ⟨(2123/2500),(2167/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8797/10000)
  · exact ⟨(2167/2500),(8797/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4453/5000)
  · exact ⟨(8797/10000),(4453/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (901/1000)
  · exact ⟨(4453/5000),(901/1000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9123/10000)
  · exact ⟨(901/1000),(9123/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (579/625)
  · exact ⟨(9123/10000),(579/625),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4739/5000)
  · exact ⟨(579/625),(4739/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4739/5000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg13 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 13 := by
  by_cases h0 : u ≤ (3847/5000)
  · exact ⟨(0/1),(3847/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8321/10000)
  · exact ⟨(3847/5000),(8321/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (43/50)
  · exact ⟨(8321/10000),(43/50),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8769/10000)
  · exact ⟨(43/50),(8769/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2223/2500)
  · exact ⟨(8769/10000),(2223/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2249/2500)
  · exact ⟨(2223/2500),(2249/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1819/2000)
  · exact ⟨(2249/2500),(1819/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4601/5000)
  · exact ⟨(1819/2000),(4601/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9337/10000)
  · exact ⟨(4601/5000),(9337/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9337/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg14 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 14 := by
  by_cases h0 : u ≤ (3901/5000)
  · exact ⟨(0/1),(3901/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8421/10000)
  · exact ⟨(3901/5000),(8421/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2173/2500)
  · exact ⟨(8421/10000),(2173/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4427/5000)
  · exact ⟨(2173/2500),(4427/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8971/10000)
  · exact ⟨(4427/5000),(8971/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9069/10000)
  · exact ⟨(8971/10000),(9069/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4581/5000)
  · exact ⟨(9069/10000),(4581/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9263/10000)
  · exact ⟨(4581/5000),(9263/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (939/1000)
  · exact ⟨(9263/10000),(939/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(939/1000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg15 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 15 := by
  by_cases h0 : u ≤ (7899/10000)
  · exact ⟨(0/1),(7899/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (851/1000)
  · exact ⟨(7899/10000),(851/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8773/10000)
  · exact ⟨(851/1000),(8773/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (558/625)
  · exact ⟨(8773/10000),(558/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (113/125)
  · exact ⟨(558/625),(113/125),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9133/10000)
  · exact ⟨(113/125),(9133/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9221/10000)
  · exact ⟨(9133/10000),(9221/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2329/2500)
  · exact ⟨(9221/10000),(2329/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1887/2000)
  · exact ⟨(2329/2500),(1887/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1887/2000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg16 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 16 := by
  by_cases h0 : u ≤ (7987/10000)
  · exact ⟨(0/1),(7987/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8589/10000)
  · exact ⟨(7987/10000),(8589/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2211/2500)
  · exact ⟨(8589/10000),(2211/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8993/10000)
  · exact ⟨(2211/2500),(8993/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9099/10000)
  · exact ⟨(8993/10000),(9099/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4593/5000)
  · exact ⟨(9099/10000),(4593/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2317/2500)
  · exact ⟨(4593/5000),(2317/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2339/2500)
  · exact ⟨(2317/2500),(2339/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1893/2000)
  · exact ⟨(2339/2500),(1893/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1893/2000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg17 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 17 := by
  by_cases h0 : u ≤ (8067/10000)
  · exact ⟨(0/1),(8067/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8659/10000)
  · exact ⟨(8067/10000),(8659/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4453/5000)
  · exact ⟨(8659/10000),(4453/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9049/10000)
  · exact ⟨(4453/5000),(9049/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (183/200)
  · exact ⟨(9049/10000),(183/200),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (577/625)
  · exact ⟨(183/200),(577/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9309/10000)
  · exact ⟨(577/625),(9309/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (939/1000)
  · exact ⟨(9309/10000),(939/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (949/1000)
  · exact ⟨(939/1000),(949/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(949/1000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg18 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 18 := by
  by_cases h0 : u ≤ (8139/10000)
  · exact ⟨(0/1),(8139/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4361/5000)
  · exact ⟨(8139/10000),(4361/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8961/10000)
  · exact ⟨(4361/5000),(8961/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4549/5000)
  · exact ⟨(8961/10000),(4549/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4597/5000)
  · exact ⟨(4549/5000),(4597/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9271/10000)
  · exact ⟨(4597/5000),(9271/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9343/10000)
  · exact ⟨(9271/10000),(9343/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4709/5000)
  · exact ⟨(9343/10000),(4709/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4709/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg19 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 19 := by
  by_cases h0 : u ≤ (4103/5000)
  · exact ⟨(0/1),(4103/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8779/10000)
  · exact ⟨(4103/5000),(8779/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9011/10000)
  · exact ⟨(8779/10000),(9011/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4571/5000)
  · exact ⟨(9011/10000),(4571/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9233/10000)
  · exact ⟨(4571/5000),(9233/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4653/5000)
  · exact ⟨(9233/10000),(4653/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9373/10000)
  · exact ⟨(4653/5000),(9373/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4721/5000)
  · exact ⟨(9373/10000),(4721/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4721/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg20 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 20 := by
  by_cases h0 : u ≤ (8267/10000)
  · exact ⟨(0/1),(8267/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8831/10000)
  · exact ⟨(8267/10000),(8831/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (566/625)
  · exact ⟨(8831/10000),(566/625),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4591/5000)
  · exact ⟨(566/625),(4591/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2317/2500)
  · exact ⟨(4591/5000),(2317/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9337/10000)
  · exact ⟨(2317/2500),(9337/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9399/10000)
  · exact ⟨(9337/10000),(9399/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4731/5000)
  · exact ⟨(9399/10000),(4731/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg21 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 21 := by
  by_cases h0 : u ≤ (8323/10000)
  · exact ⟨(0/1),(8323/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4439/5000)
  · exact ⟨(8323/10000),(4439/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1137/1250)
  · exact ⟨(4439/5000),(1137/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9217/10000)
  · exact ⟨(1137/1250),(9217/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9299/10000)
  · exact ⟨(9217/10000),(9299/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2341/2500)
  · exact ⟨(9299/10000),(2341/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4711/5000)
  · exact ⟨(2341/2500),(4711/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (237/250)
  · exact ⟨(4711/5000),(237/250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg22 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 22 := by
  by_cases h0 : u ≤ (1047/1250)
  · exact ⟨(0/1),(1047/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8921/10000)
  · exact ⟨(1047/1250),(8921/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9133/10000)
  · exact ⟨(8921/10000),(9133/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9249/10000)
  · exact ⟨(9133/10000),(9249/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9327/10000)
  · exact ⟨(9249/10000),(9327/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2347/2500)
  · exact ⟨(9327/10000),(2347/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4721/5000)
  · exact ⟨(2347/2500),(4721/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1899/2000)
  · exact ⟨(4721/5000),(1899/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1899/2000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg23 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 23 := by
  by_cases h0 : u ≤ (337/400)
  · exact ⟨(0/1),(337/400),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8961/10000)
  · exact ⟨(337/400),(8961/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4583/5000)
  · exact ⟨(8961/10000),(4583/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4639/5000)
  · exact ⟨(4583/5000),(4639/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9353/10000)
  · exact ⟨(4639/5000),(9353/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9411/10000)
  · exact ⟨(9353/10000),(9411/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9461/10000)
  · exact ⟨(9411/10000),(9461/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9461/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg24 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 24 := by
  by_cases h0 : u ≤ (847/1000)
  · exact ⟨(0/1),(847/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4499/5000)
  · exact ⟨(847/1000),(4499/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9197/10000)
  · exact ⟨(4499/5000),(9197/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1861/2000)
  · exact ⟨(9197/10000),(1861/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (586/625)
  · exact ⟨(1861/2000),(586/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9431/10000)
  · exact ⟨(586/625),(9431/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4739/5000)
  · exact ⟨(9431/10000),(4739/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4739/5000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg25 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 25 := by
  by_cases h0 : u ≤ (8513/10000)
  · exact ⟨(0/1),(8513/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1129/1250)
  · exact ⟨(8513/10000),(1129/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4613/5000)
  · exact ⟨(1129/1250),(4613/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9329/10000)
  · exact ⟨(4613/5000),(9329/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9397/10000)
  · exact ⟨(9329/10000),(9397/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9449/10000)
  · exact ⟨(9397/10000),(9449/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9493/10000)
  · exact ⟨(9449/10000),(9493/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9493/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg26 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 26 := by
  by_cases h0 : u ≤ (1069/1250)
  · exact ⟨(0/1),(1069/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9063/10000)
  · exact ⟨(1069/1250),(9063/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2313/2500)
  · exact ⟨(9063/10000),(2313/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1169/1250)
  · exact ⟨(2313/2500),(1169/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9417/10000)
  · exact ⟨(1169/1250),(9417/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4733/5000)
  · exact ⟨(9417/10000),(4733/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4733/5000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg27 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 27 := by
  by_cases h0 : u ≤ (859/1000)
  · exact ⟨(0/1),(859/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2273/2500)
  · exact ⟨(859/1000),(2273/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2319/2500)
  · exact ⟨(2273/2500),(2319/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2343/2500)
  · exact ⟨(2319/2500),(2343/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4717/5000)
  · exact ⟨(2343/2500),(4717/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (237/250)
  · exact ⟨(4717/5000),(237/250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg28 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 28 := by
  by_cases h0 : u ≤ (69/80)
  · exact ⟨(0/1),(69/80),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (114/125)
  · exact ⟨(69/80),(114/125),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4649/5000)
  · exact ⟨(114/125),(4649/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9391/10000)
  · exact ⟨(4649/5000),(9391/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9451/10000)
  · exact ⟨(9391/10000),(9451/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1899/2000)
  · exact ⟨(9451/10000),(1899/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1899/2000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg29 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 29 := by
  by_cases h0 : u ≤ (4329/5000)
  · exact ⟨(0/1),(4329/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1829/2000)
  · exact ⟨(4329/5000),(1829/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9319/10000)
  · exact ⟨(1829/2000),(9319/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9409/10000)
  · exact ⟨(9319/10000),(9409/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4733/5000)
  · exact ⟨(9409/10000),(4733/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4733/5000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg30 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 30 := by
  by_cases h0 : u ≤ (869/1000)
  · exact ⟨(0/1),(869/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9169/10000)
  · exact ⟨(869/1000),(9169/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9339/10000)
  · exact ⟨(9169/10000),(9339/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4713/5000)
  · exact ⟨(9339/10000),(4713/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9481/10000)
  · exact ⟨(4713/5000),(9481/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9481/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg31 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 31 := by
  by_cases h0 : u ≤ (109/125)
  · exact ⟨(0/1),(109/125),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1149/1250)
  · exact ⟨(109/125),(1149/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9357/10000)
  · exact ⟨(1149/1250),(9357/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9441/10000)
  · exact ⟨(9357/10000),(9441/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4747/5000)
  · exact ⟨(9441/10000),(4747/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg32 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 32 := by
  by_cases h0 : u ≤ (2187/2500)
  · exact ⟨(0/1),(2187/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9213/10000)
  · exact ⟨(2187/2500),(9213/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4687/5000)
  · exact ⟨(9213/10000),(4687/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1891/2000)
  · exact ⟨(4687/5000),(1891/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1891/2000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg33 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 33 := by
  by_cases h0 : u ≤ (351/400)
  · exact ⟨(0/1),(351/400),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9233/10000)
  · exact ⟨(351/400),(9233/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (939/1000)
  · exact ⟨(9233/10000),(939/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9469/10000)
  · exact ⟨(939/1000),(9469/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9469/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg34 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 34 := by
  by_cases h0 : u ≤ (22/25)
  · exact ⟨(0/1),(22/25),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2313/2500)
  · exact ⟨(22/25),(2313/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4703/5000)
  · exact ⟨(2313/2500),(4703/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4741/5000)
  · exact ⟨(4703/5000),(4741/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4741/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg35 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 35 := by
  by_cases h0 : u ≤ (353/400)
  · exact ⟨(0/1),(353/400),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (927/1000)
  · exact ⟨(353/400),(927/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (471/500)
  · exact ⟨(927/1000),(471/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4747/5000)
  · exact ⟨(471/500),(4747/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg36 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 36 := by
  by_cases h0 : u ≤ (553/625)
  · exact ⟨(0/1),(553/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9287/10000)
  · exact ⟨(553/625),(9287/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4717/5000)
  · exact ⟨(9287/10000),(4717/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4717/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg37 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 37 := by
  by_cases h0 : u ≤ (887/1000)
  · exact ⟨(0/1),(887/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9303/10000)
  · exact ⟨(887/1000),(9303/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4723/5000)
  · exact ⟨(9303/10000),(4723/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4723/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg38 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 38 := by
  by_cases h0 : u ≤ (8891/10000)
  · exact ⟨(0/1),(8891/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4659/5000)
  · exact ⟨(8891/10000),(4659/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4729/5000)
  · exact ⟨(4659/5000),(4729/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4729/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg39 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 39 := by
  by_cases h0 : u ≤ (557/625)
  · exact ⟨(0/1),(557/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9333/10000)
  · exact ⟨(557/625),(9333/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (947/1000)
  · exact ⟨(9333/10000),(947/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg40 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 40 := by
  by_cases h0 : u ≤ (8931/10000)
  · exact ⟨(0/1),(8931/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4673/5000)
  · exact ⟨(8931/10000),(4673/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9481/10000)
  · exact ⟨(4673/5000),(9481/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9481/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg41 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 41 := by
  by_cases h0 : u ≤ (179/200)
  · exact ⟨(0/1),(179/200),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (117/125)
  · exact ⟨(179/200),(117/125),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2373/2500)
  · exact ⟨(117/125),(2373/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2373/2500),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg42 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 42 := by
  by_cases h0 : u ≤ (1121/1250)
  · exact ⟨(0/1),(1121/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2343/2500)
  · exact ⟨(1121/1250),(2343/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2343/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg43 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 43 := by
  by_cases h0 : u ≤ (1797/2000)
  · exact ⟨(0/1),(1797/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1173/1250)
  · exact ⟨(1797/2000),(1173/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1173/1250),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg44 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 44 := by
  by_cases h0 : u ≤ (9001/10000)
  · exact ⟨(0/1),(9001/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2349/2500)
  · exact ⟨(9001/10000),(2349/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2349/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg45 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 45 := by
  by_cases h0 : u ≤ (9017/10000)
  · exact ⟨(0/1),(9017/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9407/10000)
  · exact ⟨(9017/10000),(9407/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9407/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg46 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 46 := by
  by_cases h0 : u ≤ (9033/10000)
  · exact ⟨(0/1),(9033/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4709/5000)
  · exact ⟨(9033/10000),(4709/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4709/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg47 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 47 := by
  by_cases h0 : u ≤ (1131/1250)
  · exact ⟨(0/1),(1131/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2357/2500)
  · exact ⟨(1131/1250),(2357/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2357/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg48 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 48 := by
  by_cases h0 : u ≤ (4531/5000)
  · exact ⟨(0/1),(4531/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9437/10000)
  · exact ⟨(4531/5000),(9437/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9437/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg49 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 49 := by
  by_cases h0 : u ≤ (2269/2500)
  · exact ⟨(0/1),(2269/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9447/10000)
  · exact ⟨(2269/2500),(9447/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9447/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg50 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 50 := by
  by_cases h0 : u ≤ (9089/10000)
  · exact ⟨(0/1),(9089/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (591/625)
  · exact ⟨(9089/10000),(591/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(591/625),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg51 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 51 := by
  by_cases h0 : u ≤ (4551/5000)
  · exact ⟨(0/1),(4551/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1893/2000)
  · exact ⟨(4551/5000),(1893/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1893/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg52 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 52 := by
  by_cases h0 : u ≤ (1823/2000)
  · exact ⟨(0/1),(1823/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9473/10000)
  · exact ⟨(1823/2000),(9473/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9473/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg53 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 53 := by
  by_cases h0 : u ≤ (9127/10000)
  · exact ⟨(0/1),(9127/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9481/10000)
  · exact ⟨(9127/10000),(9481/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9481/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg54 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 54 := by
  by_cases h0 : u ≤ (4569/5000)
  · exact ⟨(0/1),(4569/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9489/10000)
  · exact ⟨(4569/5000),(9489/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9489/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg55 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 55 := by
  by_cases h0 : u ≤ (183/200)
  · exact ⟨(0/1),(183/200),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9497/10000)
  · exact ⟨(183/200),(9497/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9497/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg56 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 56 := by
  by_cases h0 : u ≤ (9161/10000)
  · exact ⟨(0/1),(9161/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9161/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg57 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 57 := by
  by_cases h0 : u ≤ (2293/2500)
  · exact ⟨(0/1),(2293/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2293/2500),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg58 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 58 := by
  by_cases h0 : u ≤ (4591/5000)
  · exact ⟨(0/1),(4591/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4591/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg59 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 59 := by
  by_cases h0 : u ≤ (1149/1250)
  · exact ⟨(0/1),(1149/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1149/1250),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg60 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 60 := by
  by_cases h0 : u ≤ (4601/5000)
  · exact ⟨(0/1),(4601/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4601/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg61 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 61 := by
  by_cases h0 : u ≤ (9211/10000)
  · exact ⟨(0/1),(9211/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9211/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg62 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 62 := by
  by_cases h0 : u ≤ (9221/10000)
  · exact ⟨(0/1),(9221/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9221/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg63 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 63 := by
  by_cases h0 : u ≤ (923/1000)
  · exact ⟨(0/1),(923/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(923/1000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg64 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 64 := by
  by_cases h0 : u ≤ (4619/5000)
  · exact ⟨(0/1),(4619/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4619/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg65 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 65 := by
  by_cases h0 : u ≤ (9247/10000)
  · exact ⟨(0/1),(9247/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9247/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg66 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 66 := by
  by_cases h0 : u ≤ (1851/2000)
  · exact ⟨(0/1),(1851/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1851/2000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg67 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 67 := by
  by_cases h0 : u ≤ (579/625)
  · exact ⟨(0/1),(579/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(579/625),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg68 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 68 := by
  by_cases h0 : u ≤ (9271/10000)
  · exact ⟨(0/1),(9271/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9271/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps3deg69 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) 69 := by
  by_cases h0 : u ≤ (9279/10000)
  · exact ⟨(0/1),(9279/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9279/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
theorem spectralEpsilonCover3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) {i : ℕ}
    (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (361/42700) (1783/170800) i := by
  interval_cases i
  · exact eps3deg2 u hl hh
  · exact eps3deg3 u hl hh
  · exact eps3deg4 u hl hh
  · exact eps3deg5 u hl hh
  · exact eps3deg6 u hl hh
  · exact eps3deg7 u hl hh
  · exact eps3deg8 u hl hh
  · exact eps3deg9 u hl hh
  · exact eps3deg10 u hl hh
  · exact eps3deg11 u hl hh
  · exact eps3deg12 u hl hh
  · exact eps3deg13 u hl hh
  · exact eps3deg14 u hl hh
  · exact eps3deg15 u hl hh
  · exact eps3deg16 u hl hh
  · exact eps3deg17 u hl hh
  · exact eps3deg18 u hl hh
  · exact eps3deg19 u hl hh
  · exact eps3deg20 u hl hh
  · exact eps3deg21 u hl hh
  · exact eps3deg22 u hl hh
  · exact eps3deg23 u hl hh
  · exact eps3deg24 u hl hh
  · exact eps3deg25 u hl hh
  · exact eps3deg26 u hl hh
  · exact eps3deg27 u hl hh
  · exact eps3deg28 u hl hh
  · exact eps3deg29 u hl hh
  · exact eps3deg30 u hl hh
  · exact eps3deg31 u hl hh
  · exact eps3deg32 u hl hh
  · exact eps3deg33 u hl hh
  · exact eps3deg34 u hl hh
  · exact eps3deg35 u hl hh
  · exact eps3deg36 u hl hh
  · exact eps3deg37 u hl hh
  · exact eps3deg38 u hl hh
  · exact eps3deg39 u hl hh
  · exact eps3deg40 u hl hh
  · exact eps3deg41 u hl hh
  · exact eps3deg42 u hl hh
  · exact eps3deg43 u hl hh
  · exact eps3deg44 u hl hh
  · exact eps3deg45 u hl hh
  · exact eps3deg46 u hl hh
  · exact eps3deg47 u hl hh
  · exact eps3deg48 u hl hh
  · exact eps3deg49 u hl hh
  · exact eps3deg50 u hl hh
  · exact eps3deg51 u hl hh
  · exact eps3deg52 u hl hh
  · exact eps3deg53 u hl hh
  · exact eps3deg54 u hl hh
  · exact eps3deg55 u hl hh
  · exact eps3deg56 u hl hh
  · exact eps3deg57 u hl hh
  · exact eps3deg58 u hl hh
  · exact eps3deg59 u hl hh
  · exact eps3deg60 u hl hh
  · exact eps3deg61 u hl hh
  · exact eps3deg62 u hl hh
  · exact eps3deg63 u hl hh
  · exact eps3deg64 u hl hh
  · exact eps3deg65 u hl hh
  · exact eps3deg66 u hl hh
  · exact eps3deg67 u hl hh
  · exact eps3deg68 u hl hh
  · exact eps3deg69 u hl hh
#print axioms spectralEpsilonCover3
end HTTrees
