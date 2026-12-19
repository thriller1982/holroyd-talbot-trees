module

public import HTTrees.SpectralEpsilonFast
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem eps4deg2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 2 := by
  by_cases h0 : u ≤ (4299/10000)
  · exact ⟨(0/1),(4299/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2497/5000)
  · exact ⟨(4299/10000),(2497/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (691/1250)
  · exact ⟨(2497/5000),(691/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (6173/10000)
  · exact ⟨(691/1250),(6173/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7387/10000)
  · exact ⟨(6173/10000),(7387/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(7387/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 3 := by
  by_cases h0 : u ≤ (4841/10000)
  · exact ⟨(0/1),(4841/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1069/2000)
  · exact ⟨(4841/10000),(1069/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2791/5000)
  · exact ⟨(1069/2000),(2791/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2863/5000)
  · exact ⟨(2791/5000),(2863/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (233/400)
  · exact ⟨(2863/5000),(233/400),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (5899/10000)
  · exact ⟨(233/400),(5899/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2979/5000)
  · exact ⟨(5899/10000),(2979/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (751/1250)
  · exact ⟨(2979/5000),(751/1250),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (6051/10000)
  · exact ⟨(751/1250),(6051/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (6089/10000)
  · exact ⟨(6051/10000),(6089/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1531/2500)
  · exact ⟨(6089/10000),(1531/2500),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (3079/5000)
  · exact ⟨(1531/2500),(3079/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (619/1000)
  · exact ⟨(3079/5000),(619/1000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (3111/5000)
  · exact ⟨(619/1000),(3111/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (1251/2000)
  · exact ⟨(3111/5000),(1251/2000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (6289/10000)
  · exact ⟨(1251/2000),(6289/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (253/400)
  · exact ⟨(6289/10000),(253/400),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (1591/2500)
  · exact ⟨(253/400),(1591/2500),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (801/1250)
  · exact ⟨(1591/2500),(801/1250),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (6459/10000)
  · exact ⟨(801/1250),(6459/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (163/250)
  · exact ⟨(6459/10000),(163/250),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (1319/2000)
  · exact ⟨(163/250),(1319/2000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (6693/10000)
  · exact ⟨(1319/2000),(6693/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (6829/10000)
  · exact ⟨(6693/10000),(6829/10000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (1407/2000)
  · exact ⟨(6829/10000),(1407/2000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (739/1000)
  · exact ⟨(1407/2000),(739/1000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (2037/2500)
  · exact ⟨(739/1000),(2037/2500),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2037/2500),(19/20),by norm_num,le_of_not_ge h26,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 4 := by
  by_cases h0 : u ≤ (2719/5000)
  · exact ⟨(0/1),(2719/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5967/10000)
  · exact ⟨(2719/5000),(5967/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (621/1000)
  · exact ⟨(5967/10000),(621/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3177/5000)
  · exact ⟨(621/1000),(3177/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (129/200)
  · exact ⟨(3177/5000),(129/200),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (6519/10000)
  · exact ⟨(129/200),(6519/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1643/2500)
  · exact ⟨(6519/10000),(1643/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (3307/5000)
  · exact ⟨(1643/2500),(3307/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (6649/10000)
  · exact ⟨(3307/5000),(6649/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (3339/5000)
  · exact ⟨(6649/10000),(3339/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (6703/10000)
  · exact ⟨(3339/5000),(6703/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (269/400)
  · exact ⟨(6703/10000),(269/400),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (843/1250)
  · exact ⟨(269/400),(843/1250),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (6761/10000)
  · exact ⟨(843/1250),(6761/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (6777/10000)
  · exact ⟨(6761/10000),(6777/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (849/1250)
  · exact ⟨(6777/10000),(849/1250),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (3403/5000)
  · exact ⟨(849/1250),(3403/5000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6819/10000)
  · exact ⟨(3403/5000),(6819/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (6831/10000)
  · exact ⟨(6819/10000),(6831/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (6843/10000)
  · exact ⟨(6831/10000),(6843/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (3427/5000)
  · exact ⟨(6843/10000),(3427/5000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (1373/2000)
  · exact ⟨(3427/5000),(1373/2000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (1719/2500)
  · exact ⟨(1373/2000),(1719/2500),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (3443/5000)
  · exact ⟨(1719/2500),(3443/5000),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (431/625)
  · exact ⟨(3443/5000),(431/625),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (3453/5000)
  · exact ⟨(431/625),(3453/5000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (1729/2500)
  · exact ⟨(3453/5000),(1729/2500),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (6927/10000)
  · exact ⟨(1729/2500),(6927/10000),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (3469/5000)
  · exact ⟨(6927/10000),(3469/5000),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (6949/10000)
  · exact ⟨(3469/5000),(6949/10000),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (6961/10000)
  · exact ⟨(6949/10000),(6961/10000),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h31 : u ≤ (6973/10000)
  · exact ⟨(6961/10000),(6973/10000),by norm_num,le_of_not_ge h30,h31,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h32 : u ≤ (3493/5000)
  · exact ⟨(6973/10000),(3493/5000),by norm_num,le_of_not_ge h31,h32,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h33 : u ≤ (7/10)
  · exact ⟨(3493/5000),(7/10),by norm_num,le_of_not_ge h32,h33,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h34 : u ≤ (1403/2000)
  · exact ⟨(7/10),(1403/2000),by norm_num,le_of_not_ge h33,h34,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h35 : u ≤ (7031/10000)
  · exact ⟨(1403/2000),(7031/10000),by norm_num,le_of_not_ge h34,h35,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h36 : u ≤ (881/1250)
  · exact ⟨(7031/10000),(881/1250),by norm_num,le_of_not_ge h35,h36,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h37 : u ≤ (7067/10000)
  · exact ⟨(881/1250),(7067/10000),by norm_num,le_of_not_ge h36,h37,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h38 : u ≤ (7089/10000)
  · exact ⟨(7067/10000),(7089/10000),by norm_num,le_of_not_ge h37,h38,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h39 : u ≤ (3557/5000)
  · exact ⟨(7089/10000),(3557/5000),by norm_num,le_of_not_ge h38,h39,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h40 : u ≤ (3571/5000)
  · exact ⟨(3557/5000),(3571/5000),by norm_num,le_of_not_ge h39,h40,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h41 : u ≤ (287/400)
  · exact ⟨(3571/5000),(287/400),by norm_num,le_of_not_ge h40,h41,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h42 : u ≤ (1443/2000)
  · exact ⟨(287/400),(1443/2000),by norm_num,le_of_not_ge h41,h42,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h43 : u ≤ (1453/2000)
  · exact ⟨(1443/2000),(1453/2000),by norm_num,le_of_not_ge h42,h43,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h44 : u ≤ (458/625)
  · exact ⟨(1453/2000),(458/625),by norm_num,le_of_not_ge h43,h44,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h45 : u ≤ (1853/2500)
  · exact ⟨(458/625),(1853/2500),by norm_num,le_of_not_ge h44,h45,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h46 : u ≤ (753/1000)
  · exact ⟨(1853/2500),(753/1000),by norm_num,le_of_not_ge h45,h46,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h47 : u ≤ (1927/2500)
  · exact ⟨(753/1000),(1927/2500),by norm_num,le_of_not_ge h46,h47,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h48 : u ≤ (801/1000)
  · exact ⟨(1927/2500),(801/1000),by norm_num,le_of_not_ge h47,h48,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h49 : u ≤ (8631/10000)
  · exact ⟨(801/1000),(8631/10000),by norm_num,le_of_not_ge h48,h49,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(8631/10000),(19/20),by norm_num,le_of_not_ge h49,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg5 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 5 := by
  by_cases h0 : u ≤ (5923/10000)
  · exact ⟨(0/1),(5923/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (649/1000)
  · exact ⟨(5923/10000),(649/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (6757/10000)
  · exact ⟨(649/1000),(6757/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (173/250)
  · exact ⟨(6757/10000),(173/250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7033/10000)
  · exact ⟨(173/250),(7033/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (7119/10000)
  · exact ⟨(7033/10000),(7119/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (7189/10000)
  · exact ⟨(7119/10000),(7189/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (453/625)
  · exact ⟨(7189/10000),(453/625),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (7301/10000)
  · exact ⟨(453/625),(7301/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7349/10000)
  · exact ⟨(7301/10000),(7349/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1479/2000)
  · exact ⟨(7349/10000),(1479/2000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (93/125)
  · exact ⟨(1479/2000),(93/125),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (3743/5000)
  · exact ⟨(93/125),(3743/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (3767/5000)
  · exact ⟨(3743/5000),(3767/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (3793/5000)
  · exact ⟨(3767/5000),(3793/5000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1911/2500)
  · exact ⟨(3793/5000),(1911/2500),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (482/625)
  · exact ⟨(1911/2500),(482/625),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (1559/2000)
  · exact ⟨(482/625),(1559/2000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (3951/5000)
  · exact ⟨(1559/2000),(3951/5000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (161/200)
  · exact ⟨(3951/5000),(161/200),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (8277/10000)
  · exact ⟨(161/200),(8277/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (4343/5000)
  · exact ⟨(8277/10000),(4343/5000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4343/5000),(19/20),by norm_num,le_of_not_ge h21,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 6 := by
  by_cases h0 : u ≤ (789/1250)
  · exact ⟨(0/1),(789/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (691/1000)
  · exact ⟨(789/1250),(691/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7197/10000)
  · exact ⟨(691/1000),(7197/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (461/625)
  · exact ⟨(7197/10000),(461/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1501/2000)
  · exact ⟨(461/625),(1501/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (7607/10000)
  · exact ⟨(1501/2000),(7607/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1539/2000)
  · exact ⟨(7607/10000),(1539/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (311/400)
  · exact ⟨(1539/2000),(311/400),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1963/2500)
  · exact ⟨(311/400),(1963/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (7931/10000)
  · exact ⟨(1963/2500),(7931/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (501/625)
  · exact ⟨(7931/10000),(501/625),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (4057/5000)
  · exact ⟨(501/625),(4057/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (1647/2000)
  · exact ⟨(4057/5000),(1647/2000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (4199/5000)
  · exact ⟨(1647/2000),(4199/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (8647/10000)
  · exact ⟨(4199/5000),(8647/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1139/1250)
  · exact ⟨(8647/10000),(1139/1250),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1139/1250),(19/20),by norm_num,le_of_not_ge h15,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg7 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 7 := by
  by_cases h0 : u ≤ (6629/10000)
  · exact ⟨(0/1),(6629/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (29/40)
  · exact ⟨(6629/10000),(29/40),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7549/10000)
  · exact ⟨(29/40),(7549/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3869/5000)
  · exact ⟨(7549/10000),(3869/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7877/10000)
  · exact ⟨(3869/5000),(7877/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (7991/10000)
  · exact ⟨(7877/10000),(7991/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8093/10000)
  · exact ⟨(7991/10000),(8093/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (512/625)
  · exact ⟨(8093/10000),(512/625),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1659/2000)
  · exact ⟨(512/625),(1659/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (8411/10000)
  · exact ⟨(1659/2000),(8411/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1711/2000)
  · exact ⟨(8411/10000),(1711/2000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (8757/10000)
  · exact ⟨(1711/2000),(8757/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (4547/5000)
  · exact ⟨(8757/10000),(4547/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4547/5000),(19/20),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg8 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 8 := by
  by_cases h0 : u ≤ (6889/10000)
  · exact ⟨(0/1),(6889/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (3761/5000)
  · exact ⟨(6889/10000),(3761/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (3913/5000)
  · exact ⟨(3761/5000),(3913/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4009/5000)
  · exact ⟨(3913/5000),(4009/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (102/125)
  · exact ⟨(4009/5000),(102/125),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8279/10000)
  · exact ⟨(102/125),(8279/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2097/2500)
  · exact ⟨(8279/10000),(2097/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4249/5000)
  · exact ⟨(2097/2500),(4249/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (8619/10000)
  · exact ⟨(4249/5000),(8619/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (548/625)
  · exact ⟨(8619/10000),(548/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (8979/10000)
  · exact ⟨(548/625),(8979/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (9347/10000)
  · exact ⟨(8979/10000),(9347/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9347/10000),(19/20),by norm_num,le_of_not_ge h11,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg9 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 9 := by
  by_cases h0 : u ≤ (1421/2000)
  · exact ⟨(0/1),(1421/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7743/10000)
  · exact ⟨(1421/2000),(7743/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4023/5000)
  · exact ⟨(7743/10000),(4023/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8237/10000)
  · exact ⟨(4023/5000),(8237/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4189/5000)
  · exact ⟨(8237/10000),(4189/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8497/10000)
  · exact ⟨(4189/5000),(8497/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (538/625)
  · exact ⟨(8497/10000),(538/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8723/10000)
  · exact ⟨(538/625),(8723/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1771/2000)
  · exact ⟨(8723/10000),(1771/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9029/10000)
  · exact ⟨(1771/2000),(9029/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (4653/5000)
  · exact ⟨(9029/10000),(4653/5000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4653/5000),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg10 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 10 := by
  by_cases h0 : u ≤ (911/1250)
  · exact ⟨(0/1),(911/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7927/10000)
  · exact ⟨(911/1250),(7927/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4113/5000)
  · exact ⟨(7927/10000),(4113/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2103/2500)
  · exact ⟨(4113/5000),(2103/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (171/200)
  · exact ⟨(2103/2500),(171/200),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4333/5000)
  · exact ⟨(171/200),(4333/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (351/400)
  · exact ⟨(4333/5000),(351/400),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (889/1000)
  · exact ⟨(351/400),(889/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9027/10000)
  · exact ⟨(889/1000),(9027/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (576/625)
  · exact ⟨(9027/10000),(576/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(576/625),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg11 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 11 := by
  by_cases h0 : u ≤ (3723/5000)
  · exact ⟨(0/1),(3723/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4041/5000)
  · exact ⟨(3723/5000),(4041/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (67/80)
  · exact ⟨(4041/5000),(67/80),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1711/2000)
  · exact ⟨(67/80),(1711/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (543/625)
  · exact ⟨(1711/2000),(543/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (22/25)
  · exact ⟨(543/625),(22/25),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1781/2000)
  · exact ⟨(22/25),(1781/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9017/10000)
  · exact ⟨(1781/2000),(9017/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9153/10000)
  · exact ⟨(9017/10000),(9153/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2337/2500)
  · exact ⟨(9153/10000),(2337/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2337/2500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg12 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 12 := by
  by_cases h0 : u ≤ (474/625)
  · exact ⟨(0/1),(474/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1643/2000)
  · exact ⟨(474/625),(1643/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (17/20)
  · exact ⟨(1643/2000),(17/20),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4337/5000)
  · exact ⟨(17/20),(4337/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8801/10000)
  · exact ⟨(4337/5000),(8801/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8907/10000)
  · exact ⟨(8801/10000),(8907/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9007/10000)
  · exact ⟨(8907/10000),(9007/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4557/5000)
  · exact ⟨(9007/10000),(4557/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1849/2000)
  · exact ⟨(4557/5000),(1849/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (2359/2500)
  · exact ⟨(1849/2000),(2359/2500),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2359/2500),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg13 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 13 := by
  by_cases h0 : u ≤ (1541/2000)
  · exact ⟨(0/1),(1541/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (833/1000)
  · exact ⟨(1541/2000),(833/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8607/10000)
  · exact ⟨(833/1000),(8607/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8773/10000)
  · exact ⟨(8607/10000),(8773/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4447/5000)
  · exact ⟨(8773/10000),(4447/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4497/5000)
  · exact ⟨(4447/5000),(4497/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (568/625)
  · exact ⟨(4497/5000),(568/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2297/2500)
  · exact ⟨(568/625),(2297/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (931/1000)
  · exact ⟨(2297/2500),(931/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9489/10000)
  · exact ⟨(931/1000),(9489/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9489/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg14 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 14 := by
  by_cases h0 : u ≤ (7813/10000)
  · exact ⟨(0/1),(7813/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8429/10000)
  · exact ⟨(7813/10000),(8429/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4349/5000)
  · exact ⟨(8429/10000),(4349/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8857/10000)
  · exact ⟨(4349/5000),(8857/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8971/10000)
  · exact ⟨(8857/10000),(8971/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4533/5000)
  · exact ⟨(8971/10000),(4533/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4577/5000)
  · exact ⟨(4533/5000),(4577/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9247/10000)
  · exact ⟨(4577/5000),(9247/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (117/125)
  · exact ⟨(9247/10000),(117/125),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(117/125),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg15 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 15 := by
  by_cases h0 : u ≤ (791/1000)
  · exact ⟨(0/1),(791/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8517/10000)
  · exact ⟨(791/1000),(8517/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8777/10000)
  · exact ⟨(8517/10000),(8777/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (893/1000)
  · exact ⟨(8777/10000),(893/1000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4519/5000)
  · exact ⟨(893/1000),(4519/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9127/10000)
  · exact ⟨(4519/5000),(9127/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9209/10000)
  · exact ⟨(9127/10000),(9209/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1859/2000)
  · exact ⟨(9209/10000),(1859/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4699/5000)
  · exact ⟨(1859/2000),(4699/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4699/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg16 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 16 := by
  by_cases h0 : u ≤ (7997/10000)
  · exact ⟨(0/1),(7997/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1719/2000)
  · exact ⟨(7997/10000),(1719/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8847/10000)
  · exact ⟨(1719/2000),(8847/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8993/10000)
  · exact ⟨(8847/10000),(8993/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1137/1250)
  · exact ⟨(8993/10000),(1137/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9179/10000)
  · exact ⟨(1137/1250),(9179/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1157/1250)
  · exact ⟨(9179/10000),(1157/1250),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1867/2000)
  · exact ⟨(1157/1250),(1867/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9429/10000)
  · exact ⟨(1867/2000),(9429/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9429/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg17 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 17 := by
  by_cases h0 : u ≤ (2019/2500)
  · exact ⟨(0/1),(2019/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1733/2000)
  · exact ⟨(2019/2500),(1733/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8909/10000)
  · exact ⟨(1733/2000),(8909/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1131/1250)
  · exact ⟨(8909/10000),(1131/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1829/2000)
  · exact ⟨(1131/1250),(1829/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9223/10000)
  · exact ⟨(1829/2000),(9223/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4647/5000)
  · exact ⟨(9223/10000),(4647/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9367/10000)
  · exact ⟨(4647/5000),(9367/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9451/10000)
  · exact ⟨(9367/10000),(9451/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9451/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg18 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 18 := by
  by_cases h0 : u ≤ (2037/2500)
  · exact ⟨(0/1),(2037/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8727/10000)
  · exact ⟨(2037/2500),(8727/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8963/10000)
  · exact ⟨(8727/10000),(8963/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9097/10000)
  · exact ⟨(8963/10000),(9097/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9189/10000)
  · exact ⟨(9097/10000),(9189/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4631/5000)
  · exact ⟨(9189/10000),(4631/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (583/625)
  · exact ⟨(4631/5000),(583/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4697/5000)
  · exact ⟨(583/625),(4697/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (947/1000)
  · exact ⟨(4697/5000),(947/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg19 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 19 := by
  by_cases h0 : u ≤ (4107/5000)
  · exact ⟨(0/1),(4107/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (549/625)
  · exact ⟨(4107/5000),(549/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2253/2500)
  · exact ⟨(549/625),(2253/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (457/500)
  · exact ⟨(2253/2500),(457/500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9227/10000)
  · exact ⟨(457/500),(9227/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (581/625)
  · exact ⟨(9227/10000),(581/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9357/10000)
  · exact ⟨(581/625),(9357/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4709/5000)
  · exact ⟨(9357/10000),(4709/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4743/5000)
  · exact ⟨(4709/5000),(4743/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4743/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg20 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 20 := by
  by_cases h0 : u ≤ (331/400)
  · exact ⟨(0/1),(331/400),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1767/2000)
  · exact ⟨(331/400),(1767/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (566/625)
  · exact ⟨(1767/2000),(566/625),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9179/10000)
  · exact ⟨(566/625),(9179/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4631/5000)
  · exact ⟨(9179/10000),(4631/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4663/5000)
  · exact ⟨(4631/5000),(4663/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4691/5000)
  · exact ⟨(4663/5000),(4691/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9437/10000)
  · exact ⟨(4691/5000),(9437/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9497/10000)
  · exact ⟨(9437/10000),(9497/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9497/10000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg21 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 21 := by
  by_cases h0 : u ≤ (8331/10000)
  · exact ⟨(0/1),(8331/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8881/10000)
  · exact ⟨(8331/10000),(8881/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1137/1250)
  · exact ⟨(8881/10000),(1137/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9213/10000)
  · exact ⟨(1137/1250),(9213/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2323/2500)
  · exact ⟨(9213/10000),(2323/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1169/1250)
  · exact ⟨(2323/2500),(1169/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2351/2500)
  · exact ⟨(1169/1250),(2351/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4727/5000)
  · exact ⟨(2351/2500),(4727/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4727/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg22 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 22 := by
  by_cases h0 : u ≤ (8383/10000)
  · exact ⟨(0/1),(8383/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2231/2500)
  · exact ⟨(8383/10000),(2231/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2283/2500)
  · exact ⟨(2231/2500),(2283/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1849/2000)
  · exact ⟨(2283/2500),(1849/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (233/250)
  · exact ⟨(1849/2000),(233/250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9377/10000)
  · exact ⟨(233/250),(9377/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (377/400)
  · exact ⟨(9377/10000),(377/400),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9471/10000)
  · exact ⟨(377/400),(9471/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9471/10000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg23 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 23 := by
  by_cases h0 : u ≤ (8431/10000)
  · exact ⟨(0/1),(8431/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8963/10000)
  · exact ⟨(8431/10000),(8963/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1833/2000)
  · exact ⟨(8963/10000),(1833/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9273/10000)
  · exact ⟨(1833/2000),(9273/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (584/625)
  · exact ⟨(9273/10000),(584/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4699/5000)
  · exact ⟨(584/625),(4699/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9443/10000)
  · exact ⟨(4699/5000),(9443/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1897/2000)
  · exact ⟨(9443/10000),(1897/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1897/2000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg24 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 24 := by
  by_cases h0 : u ≤ (8477/10000)
  · exact ⟨(0/1),(8477/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9/10)
  · exact ⟨(8477/10000),(9/10),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2299/2500)
  · exact ⟨(9/10),(2299/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (93/100)
  · exact ⟨(2299/2500),(93/100),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9367/10000)
  · exact ⟨(93/100),(9367/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9417/10000)
  · exact ⟨(9367/10000),(9417/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9459/10000)
  · exact ⟨(9417/10000),(9459/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9497/10000)
  · exact ⟨(9459/10000),(9497/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9497/10000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg25 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 25 := by
  by_cases h0 : u ≤ (8519/10000)
  · exact ⟨(0/1),(8519/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9033/10000)
  · exact ⟨(8519/10000),(9033/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9223/10000)
  · exact ⟨(9033/10000),(9223/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9323/10000)
  · exact ⟨(9223/10000),(9323/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2347/2500)
  · exact ⟨(9323/10000),(2347/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1887/2000)
  · exact ⟨(2347/2500),(1887/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4737/5000)
  · exact ⟨(1887/2000),(4737/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4737/5000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg26 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 26 := by
  by_cases h0 : u ≤ (4279/5000)
  · exact ⟨(0/1),(4279/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1133/1250)
  · exact ⟨(4279/5000),(1133/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9249/10000)
  · exact ⟨(1133/1250),(9249/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4673/5000)
  · exact ⟨(9249/10000),(4673/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9407/10000)
  · exact ⟨(4673/5000),(9407/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2363/2500)
  · exact ⟨(9407/10000),(2363/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (593/625)
  · exact ⟨(2363/2500),(593/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(593/625),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg27 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 27 := by
  by_cases h0 : u ≤ (1719/2000)
  · exact ⟨(0/1),(1719/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9093/10000)
  · exact ⟨(1719/2000),(9093/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9273/10000)
  · exact ⟨(9093/10000),(9273/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4683/5000)
  · exact ⟨(9273/10000),(4683/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (377/400)
  · exact ⟨(4683/5000),(377/400),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9467/10000)
  · exact ⟨(377/400),(9467/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9467/10000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg28 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 28 := by
  by_cases h0 : u ≤ (863/1000)
  · exact ⟨(0/1),(863/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (114/125)
  · exact ⟨(863/1000),(114/125),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1859/2000)
  · exact ⟨(114/125),(1859/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1877/2000)
  · exact ⟨(1859/2000),(1877/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9441/10000)
  · exact ⟨(1877/2000),(9441/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9481/10000)
  · exact ⟨(9441/10000),(9481/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9481/10000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg29 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 29 := by
  by_cases h0 : u ≤ (8663/10000)
  · exact ⟨(0/1),(8663/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1829/2000)
  · exact ⟨(8663/10000),(1829/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2329/2500)
  · exact ⟨(1829/2000),(2329/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9403/10000)
  · exact ⟨(2329/2500),(9403/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (591/625)
  · exact ⟨(9403/10000),(591/625),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4747/5000)
  · exact ⟨(591/625),(4747/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg30 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 30 := by
  by_cases h0 : u ≤ (1739/2000)
  · exact ⟨(0/1),(1739/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9169/10000)
  · exact ⟨(1739/2000),(9169/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1867/2000)
  · exact ⟨(9169/10000),(1867/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9419/10000)
  · exact ⟨(1867/2000),(9419/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (947/1000)
  · exact ⟨(9419/10000),(947/1000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg31 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 31 := by
  by_cases h0 : u ≤ (2181/2500)
  · exact ⟨(0/1),(2181/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9191/10000)
  · exact ⟨(2181/2500),(9191/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9353/10000)
  · exact ⟨(9191/10000),(9353/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4717/5000)
  · exact ⟨(9353/10000),(4717/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9483/10000)
  · exact ⟨(4717/5000),(9483/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9483/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg32 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 32 := by
  by_cases h0 : u ≤ (547/625)
  · exact ⟨(0/1),(547/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2303/2500)
  · exact ⟨(547/625),(2303/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (937/1000)
  · exact ⟨(2303/2500),(937/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1181/1250)
  · exact ⟨(937/1000),(1181/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1899/2000)
  · exact ⟨(1181/1250),(1899/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1899/2000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg33 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 33 := by
  by_cases h0 : u ≤ (8779/10000)
  · exact ⟨(0/1),(8779/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (577/625)
  · exact ⟨(8779/10000),(577/625),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4693/5000)
  · exact ⟨(577/625),(4693/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4731/5000)
  · exact ⟨(4693/5000),(4731/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg34 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 34 := by
  by_cases h0 : u ≤ (2201/2500)
  · exact ⟨(0/1),(2201/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9251/10000)
  · exact ⟨(2201/2500),(9251/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9401/10000)
  · exact ⟨(9251/10000),(9401/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4737/5000)
  · exact ⟨(9401/10000),(4737/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4737/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg35 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 35 := by
  by_cases h0 : u ≤ (2207/2500)
  · exact ⟨(0/1),(2207/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9269/10000)
  · exact ⟨(2207/2500),(9269/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1177/1250)
  · exact ⟨(9269/10000),(1177/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9487/10000)
  · exact ⟨(1177/1250),(9487/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9487/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg36 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 36 := by
  by_cases h0 : u ≤ (8851/10000)
  · exact ⟨(0/1),(8851/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1857/2000)
  · exact ⟨(8851/10000),(1857/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9429/10000)
  · exact ⟨(1857/2000),(9429/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4749/5000)
  · exact ⟨(9429/10000),(4749/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4749/5000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg37 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 37 := by
  by_cases h0 : u ≤ (8873/10000)
  · exact ⟨(0/1),(8873/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9301/10000)
  · exact ⟨(8873/10000),(9301/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9441/10000)
  · exact ⟨(9301/10000),(9441/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9441/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg38 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 38 := by
  by_cases h0 : u ≤ (4447/5000)
  · exact ⟨(0/1),(4447/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2329/2500)
  · exact ⟨(4447/5000),(2329/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9453/10000)
  · exact ⟨(2329/2500),(9453/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9453/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg39 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 39 := by
  by_cases h0 : u ≤ (1783/2000)
  · exact ⟨(0/1),(1783/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9331/10000)
  · exact ⟨(1783/2000),(9331/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1893/2000)
  · exact ⟨(9331/10000),(1893/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1893/2000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg40 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 40 := by
  by_cases h0 : u ≤ (4467/5000)
  · exact ⟨(0/1),(4467/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1869/2000)
  · exact ⟨(4467/5000),(1869/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2369/2500)
  · exact ⟨(1869/2000),(2369/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2369/2500),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg41 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 41 := by
  by_cases h0 : u ≤ (1119/1250)
  · exact ⟨(0/1),(1119/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4679/5000)
  · exact ⟨(1119/1250),(4679/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9487/10000)
  · exact ⟨(4679/5000),(9487/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9487/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg42 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 42 := by
  by_cases h0 : u ≤ (897/1000)
  · exact ⟨(0/1),(897/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (937/1000)
  · exact ⟨(897/1000),(937/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1187/1250)
  · exact ⟨(937/1000),(1187/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1187/1250),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg43 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 43 := by
  by_cases h0 : u ≤ (8987/10000)
  · exact ⟨(0/1),(8987/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4691/5000)
  · exact ⟨(8987/10000),(4691/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4691/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg44 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 44 := by
  by_cases h0 : u ≤ (2251/2500)
  · exact ⟨(0/1),(2251/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4697/5000)
  · exact ⟨(2251/2500),(4697/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4697/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg45 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 45 := by
  by_cases h0 : u ≤ (451/500)
  · exact ⟨(0/1),(451/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1881/2000)
  · exact ⟨(451/500),(1881/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1881/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg46 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 46 := by
  by_cases h0 : u ≤ (1807/2000)
  · exact ⟨(0/1),(1807/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1883/2000)
  · exact ⟨(1807/2000),(1883/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1883/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg47 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 47 := by
  by_cases h0 : u ≤ (181/200)
  · exact ⟨(0/1),(181/200),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4713/5000)
  · exact ⟨(181/200),(4713/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4713/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg48 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 48 := by
  by_cases h0 : u ≤ (1133/1250)
  · exact ⟨(0/1),(1133/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1887/2000)
  · exact ⟨(1133/1250),(1887/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1887/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg49 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 49 := by
  by_cases h0 : u ≤ (4539/5000)
  · exact ⟨(0/1),(4539/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1889/2000)
  · exact ⟨(4539/5000),(1889/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1889/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg50 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 50 := by
  by_cases h0 : u ≤ (9091/10000)
  · exact ⟨(0/1),(9091/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4727/5000)
  · exact ⟨(9091/10000),(4727/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4727/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg51 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 51 := by
  by_cases h0 : u ≤ (569/625)
  · exact ⟨(0/1),(569/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4731/5000)
  · exact ⟨(569/625),(4731/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg52 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 52 := by
  by_cases h0 : u ≤ (2279/2500)
  · exact ⟨(0/1),(2279/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9471/10000)
  · exact ⟨(2279/2500),(9471/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9471/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg53 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 53 := by
  by_cases h0 : u ≤ (1141/1250)
  · exact ⟨(0/1),(1141/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9479/10000)
  · exact ⟨(1141/1250),(9479/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9479/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg54 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 54 := by
  by_cases h0 : u ≤ (457/500)
  · exact ⟨(0/1),(457/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9487/10000)
  · exact ⟨(457/500),(9487/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9487/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg55 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 55 := by
  by_cases h0 : u ≤ (9151/10000)
  · exact ⟨(0/1),(9151/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4747/5000)
  · exact ⟨(9151/10000),(4747/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4747/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg56 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 56 := by
  by_cases h0 : u ≤ (4581/5000)
  · exact ⟨(0/1),(4581/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4581/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg57 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 57 := by
  by_cases h0 : u ≤ (9173/10000)
  · exact ⟨(0/1),(9173/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9173/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg58 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 58 := by
  by_cases h0 : u ≤ (9183/10000)
  · exact ⟨(0/1),(9183/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9183/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg59 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 59 := by
  by_cases h0 : u ≤ (9193/10000)
  · exact ⟨(0/1),(9193/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9193/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg60 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 60 := by
  by_cases h0 : u ≤ (9203/10000)
  · exact ⟨(0/1),(9203/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9203/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg61 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 61 := by
  by_cases h0 : u ≤ (9213/10000)
  · exact ⟨(0/1),(9213/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9213/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg62 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 62 := by
  by_cases h0 : u ≤ (4611/5000)
  · exact ⟨(0/1),(4611/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4611/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg63 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 63 := by
  by_cases h0 : u ≤ (9231/10000)
  · exact ⟨(0/1),(9231/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9231/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg64 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 64 := by
  by_cases h0 : u ≤ (231/250)
  · exact ⟨(0/1),(231/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(231/250),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg65 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 65 := by
  by_cases h0 : u ≤ (578/625)
  · exact ⟨(0/1),(578/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(578/625),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg66 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 66 := by
  by_cases h0 : u ≤ (9257/10000)
  · exact ⟨(0/1),(9257/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9257/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg67 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 67 := by
  by_cases h0 : u ≤ (1853/2000)
  · exact ⟨(0/1),(1853/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1853/2000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg68 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 68 := by
  by_cases h0 : u ≤ (9273/10000)
  · exact ⟨(0/1),(9273/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9273/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps4deg69 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) 69 := by
  by_cases h0 : u ≤ (9281/10000)
  · exact ⟨(0/1),(9281/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9281/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
theorem spectralEpsilonCover4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) {i : ℕ}
    (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (1783/170800) (1061/85400) i := by
  interval_cases i
  · exact eps4deg2 u hl hh
  · exact eps4deg3 u hl hh
  · exact eps4deg4 u hl hh
  · exact eps4deg5 u hl hh
  · exact eps4deg6 u hl hh
  · exact eps4deg7 u hl hh
  · exact eps4deg8 u hl hh
  · exact eps4deg9 u hl hh
  · exact eps4deg10 u hl hh
  · exact eps4deg11 u hl hh
  · exact eps4deg12 u hl hh
  · exact eps4deg13 u hl hh
  · exact eps4deg14 u hl hh
  · exact eps4deg15 u hl hh
  · exact eps4deg16 u hl hh
  · exact eps4deg17 u hl hh
  · exact eps4deg18 u hl hh
  · exact eps4deg19 u hl hh
  · exact eps4deg20 u hl hh
  · exact eps4deg21 u hl hh
  · exact eps4deg22 u hl hh
  · exact eps4deg23 u hl hh
  · exact eps4deg24 u hl hh
  · exact eps4deg25 u hl hh
  · exact eps4deg26 u hl hh
  · exact eps4deg27 u hl hh
  · exact eps4deg28 u hl hh
  · exact eps4deg29 u hl hh
  · exact eps4deg30 u hl hh
  · exact eps4deg31 u hl hh
  · exact eps4deg32 u hl hh
  · exact eps4deg33 u hl hh
  · exact eps4deg34 u hl hh
  · exact eps4deg35 u hl hh
  · exact eps4deg36 u hl hh
  · exact eps4deg37 u hl hh
  · exact eps4deg38 u hl hh
  · exact eps4deg39 u hl hh
  · exact eps4deg40 u hl hh
  · exact eps4deg41 u hl hh
  · exact eps4deg42 u hl hh
  · exact eps4deg43 u hl hh
  · exact eps4deg44 u hl hh
  · exact eps4deg45 u hl hh
  · exact eps4deg46 u hl hh
  · exact eps4deg47 u hl hh
  · exact eps4deg48 u hl hh
  · exact eps4deg49 u hl hh
  · exact eps4deg50 u hl hh
  · exact eps4deg51 u hl hh
  · exact eps4deg52 u hl hh
  · exact eps4deg53 u hl hh
  · exact eps4deg54 u hl hh
  · exact eps4deg55 u hl hh
  · exact eps4deg56 u hl hh
  · exact eps4deg57 u hl hh
  · exact eps4deg58 u hl hh
  · exact eps4deg59 u hl hh
  · exact eps4deg60 u hl hh
  · exact eps4deg61 u hl hh
  · exact eps4deg62 u hl hh
  · exact eps4deg63 u hl hh
  · exact eps4deg64 u hl hh
  · exact eps4deg65 u hl hh
  · exact eps4deg66 u hl hh
  · exact eps4deg67 u hl hh
  · exact eps4deg68 u hl hh
  · exact eps4deg69 u hl hh
#print axioms spectralEpsilonCover4
end HTTrees
