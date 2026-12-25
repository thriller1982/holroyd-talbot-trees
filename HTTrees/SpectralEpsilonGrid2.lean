module

public import HTTrees.SpectralEpsilonFast
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem eps2deg2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 2 := by
  by_cases h0 : u ≤ (1079/2500)
  · exact ⟨(0/1),(1079/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5021/10000)
  · exact ⟨(1079/2500),(5021/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2787/5000)
  · exact ⟨(5021/10000),(2787/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (783/1250)
  · exact ⟨(2787/5000),(783/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1529/2000)
  · exact ⟨(783/1250),(1529/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1529/2000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg3 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 3 := by
  by_cases h0 : u ≤ (121/250)
  · exact ⟨(0/1),(121/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5347/10000)
  · exact ⟨(121/250),(5347/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (5587/10000)
  · exact ⟨(5347/10000),(5587/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (5733/10000)
  · exact ⟨(5587/10000),(5733/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1167/2000)
  · exact ⟨(5733/10000),(1167/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (739/1250)
  · exact ⟨(1167/2000),(739/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2987/5000)
  · exact ⟨(739/1250),(2987/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (6027/10000)
  · exact ⟨(2987/5000),(6027/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (3037/5000)
  · exact ⟨(6027/10000),(3037/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (6117/10000)
  · exact ⟨(3037/5000),(6117/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (3079/5000)
  · exact ⟨(6117/10000),(3079/5000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (6197/10000)
  · exact ⟨(3079/5000),(6197/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (6237/10000)
  · exact ⟨(6197/10000),(6237/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (3139/5000)
  · exact ⟨(6237/10000),(3139/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (6321/10000)
  · exact ⟨(3139/5000),(6321/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (398/625)
  · exact ⟨(6321/10000),(398/625),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (6421/10000)
  · exact ⟨(398/625),(6421/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (6483/10000)
  · exact ⟨(6421/10000),(6483/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (6559/10000)
  · exact ⟨(6483/10000),(6559/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (416/625)
  · exact ⟨(6559/10000),(416/625),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (6789/10000)
  · exact ⟨(416/625),(6789/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (3493/5000)
  · exact ⟨(6789/10000),(3493/5000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (7317/10000)
  · exact ⟨(3493/5000),(7317/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (4/5)
  · exact ⟨(7317/10000),(4/5),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4/5),(19/20),by norm_num,le_of_not_ge h23,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg4 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 4 := by
  by_cases h0 : u ≤ (1357/2500)
  · exact ⟨(0/1),(1357/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (5957/10000)
  · exact ⟨(1357/2500),(5957/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (6201/10000)
  · exact ⟨(5957/10000),(6201/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1269/2000)
  · exact ⟨(6201/10000),(1269/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (3221/5000)
  · exact ⟨(1269/2000),(3221/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (407/625)
  · exact ⟨(3221/5000),(407/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (3283/5000)
  · exact ⟨(407/625),(3283/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (6609/10000)
  · exact ⟨(3283/5000),(6609/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1661/2500)
  · exact ⟨(6609/10000),(1661/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (3337/5000)
  · exact ⟨(1661/2500),(3337/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (67/100)
  · exact ⟨(3337/5000),(67/100),by norm_num,le_of_not_ge h9,h10,by norm_num,by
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
  by_cases h14 : u ≤ (339/500)
  · exact ⟨(6763/10000),(339/500),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (1699/2500)
  · exact ⟨(339/500),(1699/2500),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (6811/10000)
  · exact ⟨(1699/2500),(6811/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (273/400)
  · exact ⟨(6811/10000),(273/400),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (6839/10000)
  · exact ⟨(273/400),(6839/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (1713/2500)
  · exact ⟨(6839/10000),(1713/2500),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (1373/2000)
  · exact ⟨(1713/2500),(1373/2000),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (3439/5000)
  · exact ⟨(1373/2000),(3439/5000),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h22 : u ≤ (6891/10000)
  · exact ⟨(3439/5000),(6891/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h23 : u ≤ (863/1250)
  · exact ⟨(6891/10000),(863/1250),by norm_num,le_of_not_ge h22,h23,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h24 : u ≤ (6917/10000)
  · exact ⟨(863/1250),(6917/10000),by norm_num,le_of_not_ge h23,h24,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h25 : u ≤ (6931/10000)
  · exact ⟨(6917/10000),(6931/10000),by norm_num,le_of_not_ge h24,h25,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h26 : u ≤ (1389/2000)
  · exact ⟨(6931/10000),(1389/2000),by norm_num,le_of_not_ge h25,h26,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h27 : u ≤ (87/125)
  · exact ⟨(1389/2000),(87/125),by norm_num,le_of_not_ge h26,h27,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h28 : u ≤ (279/400)
  · exact ⟨(87/125),(279/400),by norm_num,le_of_not_ge h27,h28,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h29 : u ≤ (6991/10000)
  · exact ⟨(279/400),(6991/10000),by norm_num,le_of_not_ge h28,h29,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h30 : u ≤ (7009/10000)
  · exact ⟨(6991/10000),(7009/10000),by norm_num,le_of_not_ge h29,h30,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h31 : u ≤ (1757/2500)
  · exact ⟨(7009/10000),(1757/2500),by norm_num,le_of_not_ge h30,h31,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h32 : u ≤ (7049/10000)
  · exact ⟨(1757/2500),(7049/10000),by norm_num,le_of_not_ge h31,h32,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h33 : u ≤ (7073/10000)
  · exact ⟨(7049/10000),(7073/10000),by norm_num,le_of_not_ge h32,h33,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h34 : u ≤ (71/100)
  · exact ⟨(7073/10000),(71/100),by norm_num,le_of_not_ge h33,h34,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h35 : u ≤ (7131/10000)
  · exact ⟨(71/100),(7131/10000),by norm_num,le_of_not_ge h34,h35,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h36 : u ≤ (448/625)
  · exact ⟨(7131/10000),(448/625),by norm_num,le_of_not_ge h35,h36,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h37 : u ≤ (7213/10000)
  · exact ⟨(448/625),(7213/10000),by norm_num,le_of_not_ge h36,h37,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h38 : u ≤ (7269/10000)
  · exact ⟨(7213/10000),(7269/10000),by norm_num,le_of_not_ge h37,h38,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h39 : u ≤ (7341/10000)
  · exact ⟨(7269/10000),(7341/10000),by norm_num,le_of_not_ge h38,h39,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h40 : u ≤ (3719/5000)
  · exact ⟨(7341/10000),(3719/5000),by norm_num,le_of_not_ge h39,h40,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h41 : u ≤ (3789/5000)
  · exact ⟨(3719/5000),(3789/5000),by norm_num,le_of_not_ge h40,h41,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h42 : u ≤ (3899/5000)
  · exact ⟨(3789/5000),(3899/5000),by norm_num,le_of_not_ge h41,h42,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h43 : u ≤ (8197/10000)
  · exact ⟨(3899/5000),(8197/10000),by norm_num,le_of_not_ge h42,h43,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h44 : u ≤ (9137/10000)
  · exact ⟨(8197/10000),(9137/10000),by norm_num,le_of_not_ge h43,h44,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9137/10000),(19/20),by norm_num,le_of_not_ge h44,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg5 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 5 := by
  by_cases h0 : u ≤ (2953/5000)
  · exact ⟨(0/1),(2953/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (809/1250)
  · exact ⟨(2953/5000),(809/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (337/500)
  · exact ⟨(809/1250),(337/500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (6903/10000)
  · exact ⟨(337/500),(6903/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (877/1250)
  · exact ⟨(6903/10000),(877/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3551/5000)
  · exact ⟨(877/1250),(3551/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1793/2500)
  · exact ⟨(3551/5000),(1793/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (452/625)
  · exact ⟨(1793/2500),(452/625),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1457/2000)
  · exact ⟨(452/625),(1457/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (3667/5000)
  · exact ⟨(1457/2000),(3667/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (7381/10000)
  · exact ⟨(3667/5000),(7381/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (7427/10000)
  · exact ⟨(7381/10000),(7427/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (3737/5000)
  · exact ⟨(7427/10000),(3737/5000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (7523/10000)
  · exact ⟨(3737/5000),(7523/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (7577/10000)
  · exact ⟨(7523/10000),(7577/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (7637/10000)
  · exact ⟨(7577/10000),(7637/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h16 : u ≤ (1927/2500)
  · exact ⟨(7637/10000),(1927/2500),by norm_num,le_of_not_ge h15,h16,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h17 : u ≤ (1559/2000)
  · exact ⟨(1927/2500),(1559/2000),by norm_num,le_of_not_ge h16,h17,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h18 : u ≤ (7909/10000)
  · exact ⟨(1559/2000),(7909/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h19 : u ≤ (807/1000)
  · exact ⟨(7909/10000),(807/1000),by norm_num,le_of_not_ge h18,h19,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h20 : u ≤ (2081/2500)
  · exact ⟨(807/1000),(2081/2500),by norm_num,le_of_not_ge h19,h20,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h21 : u ≤ (2201/2500)
  · exact ⟨(2081/2500),(2201/2500),by norm_num,le_of_not_ge h20,h21,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2201/2500),(19/20),by norm_num,le_of_not_ge h21,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg6 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 6 := by
  by_cases h0 : u ≤ (629/1000)
  · exact ⟨(0/1),(629/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (861/1250)
  · exact ⟨(629/1000),(861/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (287/400)
  · exact ⟨(861/1250),(287/400),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (3677/5000)
  · exact ⟨(287/400),(3677/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (7483/10000)
  · exact ⟨(3677/5000),(7483/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3793/5000)
  · exact ⟨(7483/10000),(3793/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (3837/5000)
  · exact ⟨(3793/5000),(3837/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (3877/5000)
  · exact ⟨(3837/5000),(3877/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (7831/10000)
  · exact ⟨(3877/5000),(7831/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (791/1000)
  · exact ⟨(7831/10000),(791/1000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (1999/2500)
  · exact ⟨(791/1000),(1999/2500),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (1619/2000)
  · exact ⟨(1999/2500),(1619/2000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (8217/10000)
  · exact ⟨(1619/2000),(8217/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h13 : u ≤ (4191/5000)
  · exact ⟨(8217/10000),(4191/5000),by norm_num,le_of_not_ge h12,h13,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h14 : u ≤ (1727/2000)
  · exact ⟨(4191/5000),(1727/2000),by norm_num,le_of_not_ge h13,h14,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h15 : u ≤ (911/1000)
  · exact ⟨(1727/2000),(911/1000),by norm_num,le_of_not_ge h14,h15,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(911/1000),(19/20),by norm_num,le_of_not_ge h15,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg7 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 7 := by
  by_cases h0 : u ≤ (1651/2500)
  · exact ⟨(0/1),(1651/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (903/1250)
  · exact ⟨(1651/2500),(903/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (7523/10000)
  · exact ⟨(903/1250),(7523/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (7713/10000)
  · exact ⟨(7523/10000),(7713/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1963/2500)
  · exact ⟨(7713/10000),(1963/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (3983/5000)
  · exact ⟨(1963/2500),(3983/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (2017/2500)
  · exact ⟨(3983/5000),(2017/2500),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8167/10000)
  · exact ⟨(2017/2500),(8167/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (827/1000)
  · exact ⟨(8167/10000),(827/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (8387/10000)
  · exact ⟨(827/1000),(8387/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (2133/2500)
  · exact ⟨(8387/10000),(2133/2500),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (4367/5000)
  · exact ⟨(2133/2500),(4367/5000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h12 : u ≤ (9071/10000)
  · exact ⟨(4367/5000),(9071/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9071/10000),(19/20),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg8 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 8 := by
  by_cases h0 : u ≤ (3431/5000)
  · exact ⟨(0/1),(3431/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1499/2000)
  · exact ⟨(3431/5000),(1499/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (39/50)
  · exact ⟨(1499/2000),(39/50),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (7993/10000)
  · exact ⟨(39/50),(7993/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8137/10000)
  · exact ⟨(7993/10000),(8137/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8257/10000)
  · exact ⟨(8137/10000),(8257/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (523/625)
  · exact ⟨(8257/10000),(523/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (106/125)
  · exact ⟨(523/625),(106/125),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (2151/2500)
  · exact ⟨(106/125),(2151/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4379/5000)
  · exact ⟨(2151/2500),(4379/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (8977/10000)
  · exact ⟨(4379/5000),(8977/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h11 : u ≤ (9367/10000)
  · exact ⟨(8977/10000),(9367/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9367/10000),(19/20),by norm_num,le_of_not_ge h11,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg9 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 9 := by
  by_cases h0 : u ≤ (3539/5000)
  · exact ⟨(0/1),(3539/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7717/10000)
  · exact ⟨(3539/5000),(7717/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4011/5000)
  · exact ⟨(7717/10000),(4011/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1643/2000)
  · exact ⟨(4011/5000),(1643/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8359/10000)
  · exact ⟨(1643/2000),(8359/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (106/125)
  · exact ⟨(8359/10000),(106/125),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4297/5000)
  · exact ⟨(106/125),(4297/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8713/10000)
  · exact ⟨(4297/5000),(8713/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (2213/2500)
  · exact ⟨(8713/10000),(2213/2500),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (4519/5000)
  · exact ⟨(2213/2500),(4519/5000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h10 : u ≤ (9343/10000)
  · exact ⟨(4519/5000),(9343/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9343/10000),(19/20),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg10 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 10 := by
  by_cases h0 : u ≤ (3631/5000)
  · exact ⟨(0/1),(3631/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (7903/10000)
  · exact ⟨(3631/5000),(7903/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1641/2000)
  · exact ⟨(7903/10000),(1641/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4197/5000)
  · exact ⟨(1641/2000),(4197/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1707/2000)
  · exact ⟨(4197/5000),(1707/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1731/2000)
  · exact ⟨(1707/2000),(1731/2000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (8769/10000)
  · exact ⟨(1731/2000),(8769/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (8891/10000)
  · exact ⟨(8769/10000),(8891/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (9039/10000)
  · exact ⟨(8891/10000),(9039/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (9251/10000)
  · exact ⟨(9039/10000),(9251/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9251/10000),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg11 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 11 := by
  by_cases h0 : u ≤ (7421/10000)
  · exact ⟨(0/1),(7421/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (403/500)
  · exact ⟨(7421/10000),(403/500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2089/2500)
  · exact ⟨(403/500),(2089/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (427/500)
  · exact ⟨(2089/2500),(427/500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8677/10000)
  · exact ⟨(427/500),(8677/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (8793/10000)
  · exact ⟨(8677/10000),(8793/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (1781/2000)
  · exact ⟨(8793/10000),(1781/2000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4513/5000)
  · exact ⟨(1781/2000),(4513/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4589/5000)
  · exact ⟨(4513/5000),(4589/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h9 : u ≤ (588/625)
  · exact ⟨(4589/5000),(588/625),by norm_num,le_of_not_ge h8,h9,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(588/625),(19/20),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg12 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 12 := by
  by_cases h0 : u ≤ (189/250)
  · exact ⟨(0/1),(189/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1639/2000)
  · exact ⟨(189/250),(1639/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2121/2500)
  · exact ⟨(1639/2000),(2121/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4331/5000)
  · exact ⟨(2121/2500),(4331/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4397/5000)
  · exact ⟨(4331/5000),(4397/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4453/5000)
  · exact ⟨(4397/5000),(4453/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4507/5000)
  · exact ⟨(4453/5000),(4507/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9133/10000)
  · exact ⟨(4507/5000),(9133/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (1857/2000)
  · exact ⟨(9133/10000),(1857/2000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1857/2000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg13 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 13 := by
  by_cases h0 : u ≤ (3841/5000)
  · exact ⟨(0/1),(3841/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8311/10000)
  · exact ⟨(3841/5000),(8311/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8593/10000)
  · exact ⟨(8311/10000),(8593/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1753/2000)
  · exact ⟨(8593/10000),(1753/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (8891/10000)
  · exact ⟨(1753/2000),(8891/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4499/5000)
  · exact ⟨(8891/10000),(4499/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4551/5000)
  · exact ⟨(4499/5000),(4551/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (9217/10000)
  · exact ⟨(4551/5000),(9217/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (4683/5000)
  · exact ⟨(9217/10000),(4683/5000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4683/5000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg14 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 14 := by
  by_cases h0 : u ≤ (7791/10000)
  · exact ⟨(0/1),(7791/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8413/10000)
  · exact ⟨(7791/10000),(8413/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8687/10000)
  · exact ⟨(8413/10000),(8687/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (2213/2500)
  · exact ⟨(8687/10000),(2213/2500),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (2243/2500)
  · exact ⟨(2213/2500),(2243/2500),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4537/5000)
  · exact ⟨(2243/2500),(4537/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9173/10000)
  · exact ⟨(4537/5000),(9173/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4641/5000)
  · exact ⟨(9173/10000),(4641/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (377/400)
  · exact ⟨(4641/5000),(377/400),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(377/400),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg15 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 15 := by
  by_cases h0 : u ≤ (7889/10000)
  · exact ⟨(0/1),(7889/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8503/10000)
  · exact ⟨(7889/10000),(8503/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8769/10000)
  · exact ⟨(8503/10000),(8769/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (8927/10000)
  · exact ⟨(8769/10000),(8927/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4521/5000)
  · exact ⟨(8927/10000),(4521/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9139/10000)
  · exact ⟨(4521/5000),(9139/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (577/625)
  · exact ⟨(9139/10000),(577/625),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (1867/2000)
  · exact ⟨(577/625),(1867/2000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h8 : u ≤ (947/1000)
  · exact ⟨(1867/2000),(947/1000),by norm_num,le_of_not_ge h7,h8,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg16 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 16 := by
  by_cases h0 : u ≤ (7977/10000)
  · exact ⟨(0/1),(7977/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4291/5000)
  · exact ⟨(7977/10000),(4291/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (221/250)
  · exact ⟨(4291/5000),(221/250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (562/625)
  · exact ⟨(221/250),(562/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9101/10000)
  · exact ⟨(562/625),(9101/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9193/10000)
  · exact ⟨(9101/10000),(9193/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9281/10000)
  · exact ⟨(9193/10000),(9281/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4689/5000)
  · exact ⟨(9281/10000),(4689/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4689/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg17 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 17 := by
  by_cases h0 : u ≤ (8057/10000)
  · exact ⟨(0/1),(8057/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8653/10000)
  · exact ⟨(8057/10000),(8653/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (8903/10000)
  · exact ⟨(8653/10000),(8903/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9049/10000)
  · exact ⟨(8903/10000),(9049/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9153/10000)
  · exact ⟨(9049/10000),(9153/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (231/250)
  · exact ⟨(9153/10000),(231/250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9323/10000)
  · exact ⟨(231/250),(9323/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (4707/5000)
  · exact ⟨(9323/10000),(4707/5000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4707/5000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg18 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 18 := by
  by_cases h0 : u ≤ (813/1000)
  · exact ⟨(0/1),(813/1000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8717/10000)
  · exact ⟨(813/1000),(8717/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (112/125)
  · exact ⟨(8717/10000),(112/125),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (91/100)
  · exact ⟨(112/125),(91/100),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9199/10000)
  · exact ⟨(91/100),(9199/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9281/10000)
  · exact ⟨(9199/10000),(9281/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9359/10000)
  · exact ⟨(9281/10000),(9359/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (2361/2500)
  · exact ⟨(9359/10000),(2361/2500),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2361/2500),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg19 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 19 := by
  by_cases h0 : u ≤ (8197/10000)
  · exact ⟨(0/1),(8197/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (351/400)
  · exact ⟨(8197/10000),(351/400),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (901/1000)
  · exact ⟨(351/400),(901/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1829/2000)
  · exact ⟨(901/1000),(1829/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (231/250)
  · exact ⟨(1829/2000),(231/250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4659/5000)
  · exact ⟨(231/250),(4659/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9391/10000)
  · exact ⟨(4659/5000),(9391/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (947/1000)
  · exact ⟨(9391/10000),(947/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(947/1000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg20 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 20 := by
  by_cases h0 : u ≤ (8259/10000)
  · exact ⟨(0/1),(8259/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8827/10000)
  · exact ⟨(8259/10000),(8827/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1811/2000)
  · exact ⟨(8827/10000),(1811/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (574/625)
  · exact ⟨(1811/2000),(574/625),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4637/5000)
  · exact ⟨(574/625),(4637/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2337/2500)
  · exact ⟨(4637/5000),(2337/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9417/10000)
  · exact ⟨(2337/2500),(9417/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h7 : u ≤ (949/1000)
  · exact ⟨(9417/10000),(949/1000),by norm_num,le_of_not_ge h6,h7,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(949/1000),(19/20),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg21 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 21 := by
  by_cases h0 : u ≤ (2079/2500)
  · exact ⟨(0/1),(2079/2500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (71/80)
  · exact ⟨(2079/2500),(71/80),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9097/10000)
  · exact ⟨(71/80),(9097/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9221/10000)
  · exact ⟨(9097/10000),(9221/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9307/10000)
  · exact ⟨(9221/10000),(9307/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9377/10000)
  · exact ⟨(9307/10000),(9377/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9441/10000)
  · exact ⟨(9377/10000),(9441/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9441/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg22 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 22 := by
  by_cases h0 : u ≤ (8369/10000)
  · exact ⟨(0/1),(8369/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8919/10000)
  · exact ⟨(8369/10000),(8919/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4567/5000)
  · exact ⟨(8919/10000),(4567/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4627/5000)
  · exact ⟨(4567/5000),(4627/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1167/1250)
  · exact ⟨(4627/5000),(1167/1250),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (4701/5000)
  · exact ⟨(1167/1250),(4701/5000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (4731/5000)
  · exact ⟨(4701/5000),(4731/5000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4731/5000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg23 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 23 := by
  by_cases h0 : u ≤ (4209/5000)
  · exact ⟨(0/1),(4209/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (8959/10000)
  · exact ⟨(4209/5000),(8959/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (573/625)
  · exact ⟨(8959/10000),(573/625),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9283/10000)
  · exact ⟨(573/625),(9283/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (4681/5000)
  · exact ⟨(9283/10000),(4681/5000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (589/625)
  · exact ⟨(4681/5000),(589/625),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9481/10000)
  · exact ⟨(589/625),(9481/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9481/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg24 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 24 := by
  by_cases h0 : u ≤ (529/625)
  · exact ⟨(0/1),(529/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2249/2500)
  · exact ⟨(529/625),(2249/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9199/10000)
  · exact ⟨(2249/2500),(9199/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (931/1000)
  · exact ⟨(9199/10000),(931/1000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1877/2000)
  · exact ⟨(931/1000),(1877/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (2361/2500)
  · exact ⟨(1877/2000),(2361/2500),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h6 : u ≤ (9497/10000)
  · exact ⟨(2361/2500),(9497/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9497/10000),(19/20),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg25 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 25 := by
  by_cases h0 : u ≤ (8507/10000)
  · exact ⟨(0/1),(8507/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (903/1000)
  · exact ⟨(8507/10000),(903/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (2307/2500)
  · exact ⟨(903/1000),(2307/2500),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1867/2000)
  · exact ⟨(2307/2500),(1867/2000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9407/10000)
  · exact ⟨(1867/2000),(9407/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (9463/10000)
  · exact ⟨(9407/10000),(9463/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9463/10000),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg26 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 26 := by
  by_cases h0 : u ≤ (8547/10000)
  · exact ⟨(0/1),(8547/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4531/5000)
  · exact ⟨(8547/10000),(4531/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4627/5000)
  · exact ⟨(4531/5000),(4627/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4679/5000)
  · exact ⟨(4627/5000),(4679/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9427/10000)
  · exact ⟨(4679/5000),(9427/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (237/250)
  · exact ⟨(9427/10000),(237/250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(237/250),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg27 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 27 := by
  by_cases h0 : u ≤ (1073/1250)
  · exact ⟨(0/1),(1073/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9091/10000)
  · exact ⟨(1073/1250),(9091/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9279/10000)
  · exact ⟨(9091/10000),(9279/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9379/10000)
  · exact ⟨(9279/10000),(9379/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (1889/2000)
  · exact ⟨(9379/10000),(1889/2000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h5 : u ≤ (1187/1250)
  · exact ⟨(1889/2000),(1187/1250),by norm_num,le_of_not_ge h4,h5,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1187/1250),(19/20),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg28 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 28 := by
  by_cases h0 : u ≤ (431/500)
  · exact ⟨(0/1),(431/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9119/10000)
  · exact ⟨(431/500),(9119/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4651/5000)
  · exact ⟨(9119/10000),(4651/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (4699/5000)
  · exact ⟨(4651/5000),(4699/5000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9461/10000)
  · exact ⟨(4699/5000),(9461/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9461/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg29 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 29 := by
  by_cases h0 : u ≤ (4327/5000)
  · exact ⟨(0/1),(4327/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1829/2000)
  · exact ⟨(4327/5000),(1829/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9323/10000)
  · exact ⟨(1829/2000),(9323/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1177/1250)
  · exact ⟨(9323/10000),(1177/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9477/10000)
  · exact ⟨(1177/1250),(9477/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9477/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg30 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 30 := by
  by_cases h0 : u ≤ (1737/2000)
  · exact ⟨(0/1),(1737/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9169/10000)
  · exact ⟨(1737/2000),(9169/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9343/10000)
  · exact ⟨(9169/10000),(9343/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9433/10000)
  · exact ⟨(9343/10000),(9433/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h4 : u ≤ (9491/10000)
  · exact ⟨(9433/10000),(9491/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9491/10000),(19/20),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg31 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 31 := by
  by_cases h0 : u ≤ (1743/2000)
  · exact ⟨(0/1),(1743/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1149/1250)
  · exact ⟨(1743/2000),(1149/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9361/10000)
  · exact ⟨(1149/1250),(9361/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9449/10000)
  · exact ⟨(9361/10000),(9449/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9449/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg32 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 32 := by
  by_cases h0 : u ≤ (1093/1250)
  · exact ⟨(0/1),(1093/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4607/5000)
  · exact ⟨(1093/1250),(4607/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9379/10000)
  · exact ⟨(4607/5000),(9379/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (1183/1250)
  · exact ⟨(9379/10000),(1183/1250),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1183/1250),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg33 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 33 := by
  by_cases h0 : u ≤ (8771/10000)
  · exact ⟨(0/1),(8771/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4617/5000)
  · exact ⟨(8771/10000),(4617/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1879/2000)
  · exact ⟨(4617/5000),(1879/2000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (9477/10000)
  · exact ⟨(1879/2000),(9477/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9477/10000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg34 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 34 := by
  by_cases h0 : u ≤ (8797/10000)
  · exact ⟨(0/1),(8797/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9253/10000)
  · exact ⟨(8797/10000),(9253/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (941/1000)
  · exact ⟨(9253/10000),(941/1000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h3 : u ≤ (949/1000)
  · exact ⟨(941/1000),(949/1000),by norm_num,le_of_not_ge h2,h3,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(949/1000),(19/20),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg35 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 35 := by
  by_cases h0 : u ≤ (8821/10000)
  · exact ⟨(0/1),(8821/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9271/10000)
  · exact ⟨(8821/10000),(9271/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (377/400)
  · exact ⟨(9271/10000),(377/400),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(377/400),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg36 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 36 := by
  by_cases h0 : u ≤ (1769/2000)
  · exact ⟨(0/1),(1769/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1161/1250)
  · exact ⟨(1769/2000),(1161/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4719/5000)
  · exact ⟨(1161/1250),(4719/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4719/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg37 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 37 := by
  by_cases h0 : u ≤ (8867/10000)
  · exact ⟨(0/1),(8867/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1163/1250)
  · exact ⟨(8867/10000),(1163/1250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9451/10000)
  · exact ⟨(1163/1250),(9451/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9451/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg38 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 38 := by
  by_cases h0 : u ≤ (1111/1250)
  · exact ⟨(0/1),(1111/1250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (233/250)
  · exact ⟨(1111/1250),(233/250),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (1183/1250)
  · exact ⟨(233/250),(1183/1250),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1183/1250),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg39 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 39 := by
  by_cases h0 : u ≤ (8909/10000)
  · exact ⟨(0/1),(8909/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4667/5000)
  · exact ⟨(8909/10000),(4667/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (379/400)
  · exact ⟨(4667/5000),(379/400),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(379/400),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg40 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 40 := by
  by_cases h0 : u ≤ (558/625)
  · exact ⟨(0/1),(558/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2337/2500)
  · exact ⟨(558/625),(2337/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (4743/5000)
  · exact ⟨(2337/2500),(4743/5000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4743/5000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg41 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 41 := by
  by_cases h0 : u ≤ (8947/10000)
  · exact ⟨(0/1),(8947/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4681/5000)
  · exact ⟨(8947/10000),(4681/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h2 : u ≤ (9497/10000)
  · exact ⟨(4681/5000),(9497/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9497/10000),(19/20),by norm_num,le_of_not_ge h2,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg42 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 42 := by
  by_cases h0 : u ≤ (1793/2000)
  · exact ⟨(0/1),(1793/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4687/5000)
  · exact ⟨(1793/2000),(4687/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4687/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg43 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 43 := by
  by_cases h0 : u ≤ (8983/10000)
  · exact ⟨(0/1),(8983/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9387/10000)
  · exact ⟨(8983/10000),(9387/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9387/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg44 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 44 := by
  by_cases h0 : u ≤ (8999/10000)
  · exact ⟨(0/1),(8999/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (4699/5000)
  · exact ⟨(8999/10000),(4699/5000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4699/5000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg45 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 45 := by
  by_cases h0 : u ≤ (1803/2000)
  · exact ⟨(0/1),(1803/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9409/10000)
  · exact ⟨(1803/2000),(9409/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9409/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg46 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 46 := by
  by_cases h0 : u ≤ (9031/10000)
  · exact ⟨(0/1),(9031/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (471/500)
  · exact ⟨(9031/10000),(471/500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(471/500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg47 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 47 := by
  by_cases h0 : u ≤ (4523/5000)
  · exact ⟨(0/1),(4523/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (943/1000)
  · exact ⟨(4523/5000),(943/1000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(943/1000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg48 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 48 := by
  by_cases h0 : u ≤ (453/500)
  · exact ⟨(0/1),(453/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (118/125)
  · exact ⟨(453/500),(118/125),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(118/125),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg49 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 49 := by
  by_cases h0 : u ≤ (4537/5000)
  · exact ⟨(0/1),(4537/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (189/200)
  · exact ⟨(4537/5000),(189/200),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(189/200),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg50 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 50 := by
  by_cases h0 : u ≤ (568/625)
  · exact ⟨(0/1),(568/625),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (9459/10000)
  · exact ⟨(568/625),(9459/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9459/10000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg51 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 51 := by
  by_cases h0 : u ≤ (9101/10000)
  · exact ⟨(0/1),(9101/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2367/2500)
  · exact ⟨(9101/10000),(2367/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2367/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg52 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 52 := by
  by_cases h0 : u ≤ (9113/10000)
  · exact ⟨(0/1),(9113/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2369/2500)
  · exact ⟨(9113/10000),(2369/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2369/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg53 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 53 := by
  by_cases h0 : u ≤ (4563/5000)
  · exact ⟨(0/1),(4563/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (1897/2000)
  · exact ⟨(4563/5000),(1897/2000),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1897/2000),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg54 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 54 := by
  by_cases h0 : u ≤ (9137/10000)
  · exact ⟨(0/1),(9137/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  by_cases h1 : u ≤ (2373/2500)
  · exact ⟨(9137/10000),(2373/2500),by norm_num,le_of_not_ge h0,h1,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(2373/2500),(19/20),by norm_num,le_of_not_ge h1,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg55 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 55 := by
  by_cases h0 : u ≤ (9149/10000)
  · exact ⟨(0/1),(9149/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9149/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg56 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 56 := by
  by_cases h0 : u ≤ (229/250)
  · exact ⟨(0/1),(229/250),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(229/250),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg57 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 57 := by
  by_cases h0 : u ≤ (9171/10000)
  · exact ⟨(0/1),(9171/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9171/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg58 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 58 := by
  by_cases h0 : u ≤ (9181/10000)
  · exact ⟨(0/1),(9181/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9181/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg59 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 59 := by
  by_cases h0 : u ≤ (9191/10000)
  · exact ⟨(0/1),(9191/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9191/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg60 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 60 := by
  by_cases h0 : u ≤ (9201/10000)
  · exact ⟨(0/1),(9201/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9201/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg61 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 61 := by
  by_cases h0 : u ≤ (9211/10000)
  · exact ⟨(0/1),(9211/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9211/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg62 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 62 := by
  by_cases h0 : u ≤ (461/500)
  · exact ⟨(0/1),(461/500),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(461/500),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg63 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 63 := by
  by_cases h0 : u ≤ (9229/10000)
  · exact ⟨(0/1),(9229/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9229/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg64 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 64 := by
  by_cases h0 : u ≤ (4619/5000)
  · exact ⟨(0/1),(4619/5000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(4619/5000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg65 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 65 := by
  by_cases h0 : u ≤ (9247/10000)
  · exact ⟨(0/1),(9247/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9247/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg66 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 66 := by
  by_cases h0 : u ≤ (1851/2000)
  · exact ⟨(0/1),(1851/2000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(1851/2000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg67 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 67 := by
  by_cases h0 : u ≤ (9263/10000)
  · exact ⟨(0/1),(9263/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9263/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg68 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 68 := by
  by_cases h0 : u ≤ (9271/10000)
  · exact ⟨(0/1),(9271/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9271/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
private theorem eps2deg69 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) 69 := by
  by_cases h0 : u ≤ (9279/10000)
  · exact ⟨(0/1),(9279/10000),by norm_num,by linarith only [hl],h0,by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
  exact ⟨(9279/10000),(19/20),by norm_num,le_of_not_ge h0,by linarith only [hh],by norm_num,by
      norm_num [spectralEpsilonCell,epsilonDir_closed,epsilonRect_closed,epsilonCorrection,epsilonA,epsilonB,Finset.prod_range_succ,max_def,min_def]⟩
theorem spectralEpsilonCover2 (u : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) {i : ℕ}
    (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧ spectralEpsilonCell p q (221/34160) (361/42700) i := by
  interval_cases i
  · exact eps2deg2 u hl hh
  · exact eps2deg3 u hl hh
  · exact eps2deg4 u hl hh
  · exact eps2deg5 u hl hh
  · exact eps2deg6 u hl hh
  · exact eps2deg7 u hl hh
  · exact eps2deg8 u hl hh
  · exact eps2deg9 u hl hh
  · exact eps2deg10 u hl hh
  · exact eps2deg11 u hl hh
  · exact eps2deg12 u hl hh
  · exact eps2deg13 u hl hh
  · exact eps2deg14 u hl hh
  · exact eps2deg15 u hl hh
  · exact eps2deg16 u hl hh
  · exact eps2deg17 u hl hh
  · exact eps2deg18 u hl hh
  · exact eps2deg19 u hl hh
  · exact eps2deg20 u hl hh
  · exact eps2deg21 u hl hh
  · exact eps2deg22 u hl hh
  · exact eps2deg23 u hl hh
  · exact eps2deg24 u hl hh
  · exact eps2deg25 u hl hh
  · exact eps2deg26 u hl hh
  · exact eps2deg27 u hl hh
  · exact eps2deg28 u hl hh
  · exact eps2deg29 u hl hh
  · exact eps2deg30 u hl hh
  · exact eps2deg31 u hl hh
  · exact eps2deg32 u hl hh
  · exact eps2deg33 u hl hh
  · exact eps2deg34 u hl hh
  · exact eps2deg35 u hl hh
  · exact eps2deg36 u hl hh
  · exact eps2deg37 u hl hh
  · exact eps2deg38 u hl hh
  · exact eps2deg39 u hl hh
  · exact eps2deg40 u hl hh
  · exact eps2deg41 u hl hh
  · exact eps2deg42 u hl hh
  · exact eps2deg43 u hl hh
  · exact eps2deg44 u hl hh
  · exact eps2deg45 u hl hh
  · exact eps2deg46 u hl hh
  · exact eps2deg47 u hl hh
  · exact eps2deg48 u hl hh
  · exact eps2deg49 u hl hh
  · exact eps2deg50 u hl hh
  · exact eps2deg51 u hl hh
  · exact eps2deg52 u hl hh
  · exact eps2deg53 u hl hh
  · exact eps2deg54 u hl hh
  · exact eps2deg55 u hl hh
  · exact eps2deg56 u hl hh
  · exact eps2deg57 u hl hh
  · exact eps2deg58 u hl hh
  · exact eps2deg59 u hl hh
  · exact eps2deg60 u hl hh
  · exact eps2deg61 u hl hh
  · exact eps2deg62 u hl hh
  · exact eps2deg63 u hl hh
  · exact eps2deg64 u hl hh
  · exact eps2deg65 u hl hh
  · exact eps2deg66 u hl hh
  · exact eps2deg67 u hl hh
  · exact eps2deg68 u hl hh
  · exact eps2deg69 u hl hh
#print axioms spectralEpsilonCover2
end HTTrees
