module

public import HTTrees.SpectralLargeGridBounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def spectralGridCell (p q : ℚ) (i : ℕ) : Prop :=
  let c : ℚ := 1-p^3+q^2*(1+q)/798
  q^(2*i-2)+(17/4)*(((q+1/400)/(1-1/400))^i*q^(i-2))*
    (max 0 (c*(i:ℚ)-1))^2≤1+(17/4)*p^6

instance (p q : ℚ) (i : ℕ) : Decidable (spectralGridCell p q i) := by
  unfold spectralGridCell
  infer_instance

private theorem gridDeg2 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 2 := by
  by_cases h0 : u≤(4332/10000)
  · exact ⟨(0/10000),(4332/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(5049/10000)
  · exact ⟨(4332/10000),(5049/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(5623/10000)
  · exact ⟨(5049/10000),(5623/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(6368/10000)
  · exact ⟨(5623/10000),(6368/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(7977/10000)
  · exact ⟨(6368/10000),(7977/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(7977/10000),(9500/10000),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg3 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 3 := by
  by_cases h0 : u≤(4827/10000)
  · exact ⟨(0/10000),(4827/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(5332/10000)
  · exact ⟨(4827/10000),(5332/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(5572/10000)
  · exact ⟨(5332/10000),(5572/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(5718/10000)
  · exact ⟨(5572/10000),(5718/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(5820/10000)
  · exact ⟨(5718/10000),(5820/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(5897/10000)
  · exact ⟨(5820/10000),(5897/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(5960/10000)
  · exact ⟨(5897/10000),(5960/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(6013/10000)
  · exact ⟨(5960/10000),(6013/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(6060/10000)
  · exact ⟨(6013/10000),(6060/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(6103/10000)
  · exact ⟨(6060/10000),(6103/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(6144/10000)
  · exact ⟨(6103/10000),(6144/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(6184/10000)
  · exact ⟨(6144/10000),(6184/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(6224/10000)
  · exact ⟨(6184/10000),(6224/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h13 : u≤(6265/10000)
  · exact ⟨(6224/10000),(6265/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h14 : u≤(6309/10000)
  · exact ⟨(6265/10000),(6309/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h15 : u≤(6357/10000)
  · exact ⟨(6309/10000),(6357/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h16 : u≤(6412/10000)
  · exact ⟨(6357/10000),(6412/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h17 : u≤(6476/10000)
  · exact ⟨(6412/10000),(6476/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h18 : u≤(6555/10000)
  · exact ⟨(6476/10000),(6555/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h19 : u≤(6657/10000)
  · exact ⟨(6555/10000),(6657/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h20 : u≤(6799/10000)
  · exact ⟨(6657/10000),(6799/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h21 : u≤(7014/10000)
  · exact ⟨(6799/10000),(7014/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h22 : u≤(7387/10000)
  · exact ⟨(7014/10000),(7387/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h23 : u≤(8203/10000)
  · exact ⟨(7387/10000),(8203/10000),by norm_num,le_of_not_ge h22,h23,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(8203/10000),(9500/10000),by norm_num,le_of_not_ge h23,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg4 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 4 := by
  by_cases h0 : u≤(5398/10000)
  · exact ⟨(0/10000),(5398/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(5922/10000)
  · exact ⟨(5398/10000),(5922/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(6163/10000)
  · exact ⟨(5922/10000),(6163/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(6304/10000)
  · exact ⟨(6163/10000),(6304/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(6398/10000)
  · exact ⟨(6304/10000),(6398/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(6465/10000)
  · exact ⟨(6398/10000),(6465/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(6516/10000)
  · exact ⟨(6465/10000),(6516/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(6556/10000)
  · exact ⟨(6516/10000),(6556/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(6588/10000)
  · exact ⟨(6556/10000),(6588/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(6615/10000)
  · exact ⟨(6588/10000),(6615/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(6638/10000)
  · exact ⟨(6615/10000),(6638/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(6658/10000)
  · exact ⟨(6638/10000),(6658/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(6675/10000)
  · exact ⟨(6658/10000),(6675/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h13 : u≤(6690/10000)
  · exact ⟨(6675/10000),(6690/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h14 : u≤(6703/10000)
  · exact ⟨(6690/10000),(6703/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h15 : u≤(6715/10000)
  · exact ⟨(6703/10000),(6715/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h16 : u≤(6726/10000)
  · exact ⟨(6715/10000),(6726/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h17 : u≤(6736/10000)
  · exact ⟨(6726/10000),(6736/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h18 : u≤(6745/10000)
  · exact ⟨(6736/10000),(6745/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h19 : u≤(6754/10000)
  · exact ⟨(6745/10000),(6754/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h20 : u≤(6762/10000)
  · exact ⟨(6754/10000),(6762/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h21 : u≤(6770/10000)
  · exact ⟨(6762/10000),(6770/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h22 : u≤(6777/10000)
  · exact ⟨(6770/10000),(6777/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h23 : u≤(6784/10000)
  · exact ⟨(6777/10000),(6784/10000),by norm_num,le_of_not_ge h22,h23,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h24 : u≤(6791/10000)
  · exact ⟨(6784/10000),(6791/10000),by norm_num,le_of_not_ge h23,h24,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h25 : u≤(6797/10000)
  · exact ⟨(6791/10000),(6797/10000),by norm_num,le_of_not_ge h24,h25,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h26 : u≤(6803/10000)
  · exact ⟨(6797/10000),(6803/10000),by norm_num,le_of_not_ge h25,h26,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h27 : u≤(6809/10000)
  · exact ⟨(6803/10000),(6809/10000),by norm_num,le_of_not_ge h26,h27,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h28 : u≤(6815/10000)
  · exact ⟨(6809/10000),(6815/10000),by norm_num,le_of_not_ge h27,h28,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h29 : u≤(6821/10000)
  · exact ⟨(6815/10000),(6821/10000),by norm_num,le_of_not_ge h28,h29,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h30 : u≤(6826/10000)
  · exact ⟨(6821/10000),(6826/10000),by norm_num,le_of_not_ge h29,h30,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h31 : u≤(6831/10000)
  · exact ⟨(6826/10000),(6831/10000),by norm_num,le_of_not_ge h30,h31,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h32 : u≤(6836/10000)
  · exact ⟨(6831/10000),(6836/10000),by norm_num,le_of_not_ge h31,h32,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h33 : u≤(6841/10000)
  · exact ⟨(6836/10000),(6841/10000),by norm_num,le_of_not_ge h32,h33,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h34 : u≤(6846/10000)
  · exact ⟨(6841/10000),(6846/10000),by norm_num,le_of_not_ge h33,h34,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h35 : u≤(6851/10000)
  · exact ⟨(6846/10000),(6851/10000),by norm_num,le_of_not_ge h34,h35,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h36 : u≤(6856/10000)
  · exact ⟨(6851/10000),(6856/10000),by norm_num,le_of_not_ge h35,h36,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h37 : u≤(6861/10000)
  · exact ⟨(6856/10000),(6861/10000),by norm_num,le_of_not_ge h36,h37,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h38 : u≤(6866/10000)
  · exact ⟨(6861/10000),(6866/10000),by norm_num,le_of_not_ge h37,h38,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h39 : u≤(6871/10000)
  · exact ⟨(6866/10000),(6871/10000),by norm_num,le_of_not_ge h38,h39,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h40 : u≤(6876/10000)
  · exact ⟨(6871/10000),(6876/10000),by norm_num,le_of_not_ge h39,h40,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h41 : u≤(6881/10000)
  · exact ⟨(6876/10000),(6881/10000),by norm_num,le_of_not_ge h40,h41,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h42 : u≤(6887/10000)
  · exact ⟨(6881/10000),(6887/10000),by norm_num,le_of_not_ge h41,h42,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h43 : u≤(6893/10000)
  · exact ⟨(6887/10000),(6893/10000),by norm_num,le_of_not_ge h42,h43,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h44 : u≤(6899/10000)
  · exact ⟨(6893/10000),(6899/10000),by norm_num,le_of_not_ge h43,h44,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h45 : u≤(6905/10000)
  · exact ⟨(6899/10000),(6905/10000),by norm_num,le_of_not_ge h44,h45,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h46 : u≤(6911/10000)
  · exact ⟨(6905/10000),(6911/10000),by norm_num,le_of_not_ge h45,h46,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h47 : u≤(6918/10000)
  · exact ⟨(6911/10000),(6918/10000),by norm_num,le_of_not_ge h46,h47,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h48 : u≤(6925/10000)
  · exact ⟨(6918/10000),(6925/10000),by norm_num,le_of_not_ge h47,h48,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h49 : u≤(6932/10000)
  · exact ⟨(6925/10000),(6932/10000),by norm_num,le_of_not_ge h48,h49,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h50 : u≤(6940/10000)
  · exact ⟨(6932/10000),(6940/10000),by norm_num,le_of_not_ge h49,h50,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h51 : u≤(6948/10000)
  · exact ⟨(6940/10000),(6948/10000),by norm_num,le_of_not_ge h50,h51,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h52 : u≤(6957/10000)
  · exact ⟨(6948/10000),(6957/10000),by norm_num,le_of_not_ge h51,h52,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h53 : u≤(6966/10000)
  · exact ⟨(6957/10000),(6966/10000),by norm_num,le_of_not_ge h52,h53,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h54 : u≤(6976/10000)
  · exact ⟨(6966/10000),(6976/10000),by norm_num,le_of_not_ge h53,h54,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h55 : u≤(6987/10000)
  · exact ⟨(6976/10000),(6987/10000),by norm_num,le_of_not_ge h54,h55,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h56 : u≤(6999/10000)
  · exact ⟨(6987/10000),(6999/10000),by norm_num,le_of_not_ge h55,h56,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h57 : u≤(7012/10000)
  · exact ⟨(6999/10000),(7012/10000),by norm_num,le_of_not_ge h56,h57,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h58 : u≤(7027/10000)
  · exact ⟨(7012/10000),(7027/10000),by norm_num,le_of_not_ge h57,h58,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h59 : u≤(7044/10000)
  · exact ⟨(7027/10000),(7044/10000),by norm_num,le_of_not_ge h58,h59,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h60 : u≤(7063/10000)
  · exact ⟨(7044/10000),(7063/10000),by norm_num,le_of_not_ge h59,h60,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h61 : u≤(7085/10000)
  · exact ⟨(7063/10000),(7085/10000),by norm_num,le_of_not_ge h60,h61,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h62 : u≤(7110/10000)
  · exact ⟨(7085/10000),(7110/10000),by norm_num,le_of_not_ge h61,h62,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h63 : u≤(7140/10000)
  · exact ⟨(7110/10000),(7140/10000),by norm_num,le_of_not_ge h62,h63,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h64 : u≤(7177/10000)
  · exact ⟨(7140/10000),(7177/10000),by norm_num,le_of_not_ge h63,h64,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h65 : u≤(7222/10000)
  · exact ⟨(7177/10000),(7222/10000),by norm_num,le_of_not_ge h64,h65,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h66 : u≤(7280/10000)
  · exact ⟨(7222/10000),(7280/10000),by norm_num,le_of_not_ge h65,h66,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h67 : u≤(7357/10000)
  · exact ⟨(7280/10000),(7357/10000),by norm_num,le_of_not_ge h66,h67,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h68 : u≤(7464/10000)
  · exact ⟨(7357/10000),(7464/10000),by norm_num,le_of_not_ge h67,h68,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h69 : u≤(7624/10000)
  · exact ⟨(7464/10000),(7624/10000),by norm_num,le_of_not_ge h68,h69,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h70 : u≤(7889/10000)
  · exact ⟨(7624/10000),(7889/10000),by norm_num,le_of_not_ge h69,h70,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h71 : u≤(8409/10000)
  · exact ⟨(7889/10000),(8409/10000),by norm_num,le_of_not_ge h70,h71,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(8409/10000),(9500/10000),by norm_num,le_of_not_ge h71,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg5 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 5 := by
  by_cases h0 : u≤(5864/10000)
  · exact ⟨(0/10000),(5864/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(6425/10000)
  · exact ⟨(5864/10000),(6425/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(6687/10000)
  · exact ⟨(6425/10000),(6687/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(6845/10000)
  · exact ⟨(6687/10000),(6845/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(6954/10000)
  · exact ⟨(6845/10000),(6954/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(7035/10000)
  · exact ⟨(6954/10000),(7035/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(7100/10000)
  · exact ⟨(7035/10000),(7100/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(7154/10000)
  · exact ⟨(7100/10000),(7154/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(7200/10000)
  · exact ⟨(7154/10000),(7200/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(7242/10000)
  · exact ⟨(7200/10000),(7242/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(7280/10000)
  · exact ⟨(7242/10000),(7280/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(7316/10000)
  · exact ⟨(7280/10000),(7316/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(7351/10000)
  · exact ⟨(7316/10000),(7351/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h13 : u≤(7386/10000)
  · exact ⟨(7351/10000),(7386/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h14 : u≤(7421/10000)
  · exact ⟨(7386/10000),(7421/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h15 : u≤(7458/10000)
  · exact ⟨(7421/10000),(7458/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h16 : u≤(7497/10000)
  · exact ⟨(7458/10000),(7497/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h17 : u≤(7540/10000)
  · exact ⟨(7497/10000),(7540/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h18 : u≤(7589/10000)
  · exact ⟨(7540/10000),(7589/10000),by norm_num,le_of_not_ge h17,h18,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h19 : u≤(7646/10000)
  · exact ⟨(7589/10000),(7646/10000),by norm_num,le_of_not_ge h18,h19,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h20 : u≤(7715/10000)
  · exact ⟨(7646/10000),(7715/10000),by norm_num,le_of_not_ge h19,h20,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h21 : u≤(7802/10000)
  · exact ⟨(7715/10000),(7802/10000),by norm_num,le_of_not_ge h20,h21,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h22 : u≤(7920/10000)
  · exact ⟨(7802/10000),(7920/10000),by norm_num,le_of_not_ge h21,h22,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h23 : u≤(8092/10000)
  · exact ⟨(7920/10000),(8092/10000),by norm_num,le_of_not_ge h22,h23,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h24 : u≤(8374/10000)
  · exact ⟨(8092/10000),(8374/10000),by norm_num,le_of_not_ge h23,h24,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h25 : u≤(8942/10000)
  · exact ⟨(8374/10000),(8942/10000),by norm_num,le_of_not_ge h24,h25,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(8942/10000),(9500/10000),by norm_num,le_of_not_ge h25,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg6 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 6 := by
  by_cases h0 : u≤(6240/10000)
  · exact ⟨(0/10000),(6240/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(6831/10000)
  · exact ⟨(6240/10000),(6831/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(7113/10000)
  · exact ⟨(6831/10000),(7113/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(7287/10000)
  · exact ⟨(7113/10000),(7287/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(7410/10000)
  · exact ⟨(7287/10000),(7410/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(7506/10000)
  · exact ⟨(7410/10000),(7506/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(7586/10000)
  · exact ⟨(7506/10000),(7586/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(7657/10000)
  · exact ⟨(7586/10000),(7657/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(7724/10000)
  · exact ⟨(7657/10000),(7724/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(7789/10000)
  · exact ⟨(7724/10000),(7789/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(7856/10000)
  · exact ⟨(7789/10000),(7856/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(7928/10000)
  · exact ⟨(7856/10000),(7928/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(8009/10000)
  · exact ⟨(7928/10000),(8009/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h13 : u≤(8106/10000)
  · exact ⟨(8009/10000),(8106/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h14 : u≤(8231/10000)
  · exact ⟨(8106/10000),(8231/10000),by norm_num,le_of_not_ge h13,h14,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h15 : u≤(8407/10000)
  · exact ⟨(8231/10000),(8407/10000),by norm_num,le_of_not_ge h14,h15,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h16 : u≤(8690/10000)
  · exact ⟨(8407/10000),(8690/10000),by norm_num,le_of_not_ge h15,h16,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h17 : u≤(9265/10000)
  · exact ⟨(8690/10000),(9265/10000),by norm_num,le_of_not_ge h16,h17,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9265/10000),(9500/10000),by norm_num,le_of_not_ge h17,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg7 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 7 := by
  by_cases h0 : u≤(6547/10000)
  · exact ⟨(0/10000),(6547/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(7160/10000)
  · exact ⟨(6547/10000),(7160/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(7454/10000)
  · exact ⟨(7160/10000),(7454/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(7638/10000)
  · exact ⟨(7454/10000),(7638/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(7772/10000)
  · exact ⟨(7638/10000),(7772/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(7879/10000)
  · exact ⟨(7772/10000),(7879/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(7972/10000)
  · exact ⟨(7879/10000),(7972/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(8059/10000)
  · exact ⟨(7972/10000),(8059/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(8146/10000)
  · exact ⟨(8059/10000),(8146/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(8239/10000)
  · exact ⟨(8146/10000),(8239/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(8345/10000)
  · exact ⟨(8239/10000),(8345/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(8477/10000)
  · exact ⟨(8345/10000),(8477/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(8659/10000)
  · exact ⟨(8477/10000),(8659/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h13 : u≤(8953/10000)
  · exact ⟨(8659/10000),(8953/10000),by norm_num,le_of_not_ge h12,h13,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(8953/10000),(9500/10000),by norm_num,le_of_not_ge h13,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg8 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 8 := by
  by_cases h0 : u≤(6802/10000)
  · exact ⟨(0/10000),(6802/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(7430/10000)
  · exact ⟨(6802/10000),(7430/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(7731/10000)
  · exact ⟨(7430/10000),(7731/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(7920/10000)
  · exact ⟨(7731/10000),(7920/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8059/10000)
  · exact ⟨(7920/10000),(8059/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8173/10000)
  · exact ⟨(8059/10000),(8173/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(8275/10000)
  · exact ⟨(8173/10000),(8275/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(8375/10000)
  · exact ⟨(8275/10000),(8375/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(8480/10000)
  · exact ⟨(8375/10000),(8480/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(8602/10000)
  · exact ⟨(8480/10000),(8602/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(8759/10000)
  · exact ⟨(8602/10000),(8759/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h11 : u≤(8992/10000)
  · exact ⟨(8759/10000),(8992/10000),by norm_num,le_of_not_ge h10,h11,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h12 : u≤(9429/10000)
  · exact ⟨(8992/10000),(9429/10000),by norm_num,le_of_not_ge h11,h12,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9429/10000),(9500/10000),by norm_num,le_of_not_ge h12,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg9 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 9 := by
  by_cases h0 : u≤(7017/10000)
  · exact ⟨(0/10000),(7017/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(7654/10000)
  · exact ⟨(7017/10000),(7654/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(7957/10000)
  · exact ⟨(7654/10000),(7957/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8147/10000)
  · exact ⟨(7957/10000),(8147/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8288/10000)
  · exact ⟨(8147/10000),(8288/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8405/10000)
  · exact ⟨(8288/10000),(8405/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(8512/10000)
  · exact ⟨(8405/10000),(8512/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(8620/10000)
  · exact ⟨(8512/10000),(8620/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(8741/10000)
  · exact ⟨(8620/10000),(8741/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(8892/10000)
  · exact ⟨(8741/10000),(8892/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(9112/10000)
  · exact ⟨(8892/10000),(9112/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9112/10000),(9500/10000),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg10 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 10 := by
  by_cases h0 : u≤(7202/10000)
  · exact ⟨(0/10000),(7202/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(7843/10000)
  · exact ⟨(7202/10000),(7843/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8145/10000)
  · exact ⟨(7843/10000),(8145/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8333/10000)
  · exact ⟨(8145/10000),(8333/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8472/10000)
  · exact ⟨(8333/10000),(8472/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8589/10000)
  · exact ⟨(8472/10000),(8589/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(8699/10000)
  · exact ⟨(8589/10000),(8699/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(8813/10000)
  · exact ⟨(8699/10000),(8813/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(8946/10000)
  · exact ⟨(8813/10000),(8946/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(9125/10000)
  · exact ⟨(8946/10000),(9125/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h10 : u≤(9422/10000)
  · exact ⟨(9125/10000),(9422/10000),by norm_num,le_of_not_ge h9,h10,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9422/10000),(9500/10000),by norm_num,le_of_not_ge h10,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg11 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 11 := by
  by_cases h0 : u≤(7363/10000)
  · exact ⟨(0/10000),(7363/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8003/10000)
  · exact ⟨(7363/10000),(8003/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8301/10000)
  · exact ⟨(8003/10000),(8301/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8486/10000)
  · exact ⟨(8301/10000),(8486/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8623/10000)
  · exact ⟨(8486/10000),(8623/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8739/10000)
  · exact ⟨(8623/10000),(8739/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(8849/10000)
  · exact ⟨(8739/10000),(8849/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(8966/10000)
  · exact ⟨(8849/10000),(8966/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(9109/10000)
  · exact ⟨(8966/10000),(9109/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(9315/10000)
  · exact ⟨(9109/10000),(9315/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9315/10000),(9500/10000),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg12 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 12 := by
  by_cases h0 : u≤(7504/10000)
  · exact ⟨(0/10000),(7504/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8142/10000)
  · exact ⟨(7504/10000),(8142/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8434/10000)
  · exact ⟨(8142/10000),(8434/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8614/10000)
  · exact ⟨(8434/10000),(8614/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8747/10000)
  · exact ⟨(8614/10000),(8747/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8860/10000)
  · exact ⟨(8747/10000),(8860/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(8969/10000)
  · exact ⟨(8860/10000),(8969/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9088/10000)
  · exact ⟨(8969/10000),(9088/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(9237/10000)
  · exact ⟨(9088/10000),(9237/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h9 : u≤(9467/10000)
  · exact ⟨(9237/10000),(9467/10000),by norm_num,le_of_not_ge h8,h9,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9467/10000),(9500/10000),by norm_num,le_of_not_ge h9,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg13 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 13 := by
  by_cases h0 : u≤(7628/10000)
  · exact ⟨(0/10000),(7628/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8262/10000)
  · exact ⟨(7628/10000),(8262/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8548/10000)
  · exact ⟨(8262/10000),(8548/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8723/10000)
  · exact ⟨(8548/10000),(8723/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8852/10000)
  · exact ⟨(8723/10000),(8852/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(8962/10000)
  · exact ⟨(8852/10000),(8962/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9069/10000)
  · exact ⟨(8962/10000),(9069/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9187/10000)
  · exact ⟨(9069/10000),(9187/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(9341/10000)
  · exact ⟨(9187/10000),(9341/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9341/10000),(9500/10000),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg14 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 14 := by
  by_cases h0 : u≤(7739/10000)
  · exact ⟨(0/10000),(7739/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8367/10000)
  · exact ⟨(7739/10000),(8367/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8647/10000)
  · exact ⟨(8367/10000),(8647/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8816/10000)
  · exact ⟨(8647/10000),(8816/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(8941/10000)
  · exact ⟨(8816/10000),(8941/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9047/10000)
  · exact ⟨(8941/10000),(9047/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9151/10000)
  · exact ⟨(9047/10000),(9151/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9268/10000)
  · exact ⟨(9151/10000),(9268/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(9424/10000)
  · exact ⟨(9268/10000),(9424/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9424/10000),(9500/10000),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg15 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 15 := by
  by_cases h0 : u≤(7839/10000)
  · exact ⟨(0/10000),(7839/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8460/10000)
  · exact ⟨(7839/10000),(8460/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8732/10000)
  · exact ⟨(8460/10000),(8732/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8896/10000)
  · exact ⟨(8732/10000),(8896/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9016/10000)
  · exact ⟨(8896/10000),(9016/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9119/10000)
  · exact ⟨(9016/10000),(9119/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9220/10000)
  · exact ⟨(9119/10000),(9220/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9335/10000)
  · exact ⟨(9220/10000),(9335/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h8 : u≤(9492/10000)
  · exact ⟨(9335/10000),(9492/10000),by norm_num,le_of_not_ge h7,h8,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9492/10000),(9500/10000),by norm_num,le_of_not_ge h8,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg16 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 16 := by
  by_cases h0 : u≤(7930/10000)
  · exact ⟨(0/10000),(7930/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8543/10000)
  · exact ⟨(7930/10000),(8543/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8808/10000)
  · exact ⟨(8543/10000),(8808/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(8966/10000)
  · exact ⟨(8808/10000),(8966/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9082/10000)
  · exact ⟨(8966/10000),(9082/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9181/10000)
  · exact ⟨(9082/10000),(9181/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9279/10000)
  · exact ⟨(9181/10000),(9279/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9391/10000)
  · exact ⟨(9279/10000),(9391/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9391/10000),(9500/10000),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg17 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 17 := by
  by_cases h0 : u≤(8012/10000)
  · exact ⟨(0/10000),(8012/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8617/10000)
  · exact ⟨(8012/10000),(8617/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8875/10000)
  · exact ⟨(8617/10000),(8875/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9028/10000)
  · exact ⟨(8875/10000),(9028/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9139/10000)
  · exact ⟨(9028/10000),(9139/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9234/10000)
  · exact ⟨(9139/10000),(9234/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9328/10000)
  · exact ⟨(9234/10000),(9328/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9437/10000)
  · exact ⟨(9328/10000),(9437/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9437/10000),(9500/10000),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg18 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 18 := by
  by_cases h0 : u≤(8087/10000)
  · exact ⟨(0/10000),(8087/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8684/10000)
  · exact ⟨(8087/10000),(8684/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8935/10000)
  · exact ⟨(8684/10000),(8935/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9082/10000)
  · exact ⟨(8935/10000),(9082/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9189/10000)
  · exact ⟨(9082/10000),(9189/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9280/10000)
  · exact ⟨(9189/10000),(9280/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9370/10000)
  · exact ⟨(9280/10000),(9370/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h7 : u≤(9475/10000)
  · exact ⟨(9370/10000),(9475/10000),by norm_num,le_of_not_ge h6,h7,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9475/10000),(9500/10000),by norm_num,le_of_not_ge h7,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg19 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 19 := by
  by_cases h0 : u≤(8156/10000)
  · exact ⟨(0/10000),(8156/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8744/10000)
  · exact ⟨(8156/10000),(8744/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(8988/10000)
  · exact ⟨(8744/10000),(8988/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9131/10000)
  · exact ⟨(8988/10000),(9131/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9234/10000)
  · exact ⟨(9131/10000),(9234/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9322/10000)
  · exact ⟨(9234/10000),(9322/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9409/10000)
  · exact ⟨(9322/10000),(9409/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9409/10000),(9500/10000),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg20 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 20 := by
  by_cases h0 : u≤(8219/10000)
  · exact ⟨(0/10000),(8219/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8799/10000)
  · exact ⟨(8219/10000),(8799/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9036/10000)
  · exact ⟨(8799/10000),(9036/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9174/10000)
  · exact ⟨(9036/10000),(9174/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9273/10000)
  · exact ⟨(9174/10000),(9273/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9357/10000)
  · exact ⟨(9273/10000),(9357/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9440/10000)
  · exact ⟨(9357/10000),(9440/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9440/10000),(9500/10000),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg21 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 21 := by
  by_cases h0 : u≤(8278/10000)
  · exact ⟨(0/10000),(8278/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8849/10000)
  · exact ⟨(8278/10000),(8849/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9080/10000)
  · exact ⟨(8849/10000),(9080/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9213/10000)
  · exact ⟨(9080/10000),(9213/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9308/10000)
  · exact ⟨(9213/10000),(9308/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9389/10000)
  · exact ⟨(9308/10000),(9389/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9469/10000)
  · exact ⟨(9389/10000),(9469/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9469/10000),(9500/10000),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg22 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 22 := by
  by_cases h0 : u≤(8332/10000)
  · exact ⟨(0/10000),(8332/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8894/10000)
  · exact ⟨(8332/10000),(8894/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9119/10000)
  · exact ⟨(8894/10000),(9119/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9248/10000)
  · exact ⟨(9119/10000),(9248/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9340/10000)
  · exact ⟨(9248/10000),(9340/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9418/10000)
  · exact ⟨(9340/10000),(9418/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h6 : u≤(9495/10000)
  · exact ⟨(9418/10000),(9495/10000),by norm_num,le_of_not_ge h5,h6,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9495/10000),(9500/10000),by norm_num,le_of_not_ge h6,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg23 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 23 := by
  by_cases h0 : u≤(8383/10000)
  · exact ⟨(0/10000),(8383/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8937/10000)
  · exact ⟨(8383/10000),(8937/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9156/10000)
  · exact ⟨(8937/10000),(9156/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9280/10000)
  · exact ⟨(9156/10000),(9280/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9368/10000)
  · exact ⟨(9280/10000),(9368/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9443/10000)
  · exact ⟨(9368/10000),(9443/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9443/10000),(9500/10000),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg24 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 24 := by
  by_cases h0 : u≤(8430/10000)
  · exact ⟨(0/10000),(8430/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(8975/10000)
  · exact ⟨(8430/10000),(8975/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9189/10000)
  · exact ⟨(8975/10000),(9189/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9310/10000)
  · exact ⟨(9189/10000),(9310/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9395/10000)
  · exact ⟨(9310/10000),(9395/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9467/10000)
  · exact ⟨(9395/10000),(9467/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9467/10000),(9500/10000),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg25 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 25 := by
  by_cases h0 : u≤(8474/10000)
  · exact ⟨(0/10000),(8474/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9011/10000)
  · exact ⟨(8474/10000),(9011/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9219/10000)
  · exact ⟨(9011/10000),(9219/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9336/10000)
  · exact ⟨(9219/10000),(9336/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9418/10000)
  · exact ⟨(9336/10000),(9418/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h5 : u≤(9487/10000)
  · exact ⟨(9418/10000),(9487/10000),by norm_num,le_of_not_ge h4,h5,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9487/10000),(9500/10000),by norm_num,le_of_not_ge h5,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg26 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 26 := by
  by_cases h0 : u≤(8516/10000)
  · exact ⟨(0/10000),(8516/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9045/10000)
  · exact ⟨(8516/10000),(9045/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9248/10000)
  · exact ⟨(9045/10000),(9248/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9361/10000)
  · exact ⟨(9248/10000),(9361/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9440/10000)
  · exact ⟨(9361/10000),(9440/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9440/10000),(9500/10000),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg27 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 27 := by
  by_cases h0 : u≤(8555/10000)
  · exact ⟨(0/10000),(8555/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9076/10000)
  · exact ⟨(8555/10000),(9076/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9274/10000)
  · exact ⟨(9076/10000),(9274/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9384/10000)
  · exact ⟨(9274/10000),(9384/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9461/10000)
  · exact ⟨(9384/10000),(9461/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9461/10000),(9500/10000),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg28 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 28 := by
  by_cases h0 : u≤(8592/10000)
  · exact ⟨(0/10000),(8592/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9105/10000)
  · exact ⟨(8592/10000),(9105/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9298/10000)
  · exact ⟨(9105/10000),(9298/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9405/10000)
  · exact ⟨(9298/10000),(9405/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9479/10000)
  · exact ⟨(9405/10000),(9479/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9479/10000),(9500/10000),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg29 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 29 := by
  by_cases h0 : u≤(8626/10000)
  · exact ⟨(0/10000),(8626/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9132/10000)
  · exact ⟨(8626/10000),(9132/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9321/10000)
  · exact ⟨(9132/10000),(9321/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9424/10000)
  · exact ⟨(9321/10000),(9424/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h4 : u≤(9496/10000)
  · exact ⟨(9424/10000),(9496/10000),by norm_num,le_of_not_ge h3,h4,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9496/10000),(9500/10000),by norm_num,le_of_not_ge h4,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg30 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 30 := by
  by_cases h0 : u≤(8659/10000)
  · exact ⟨(0/10000),(8659/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9158/10000)
  · exact ⟨(8659/10000),(9158/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9342/10000)
  · exact ⟨(9158/10000),(9342/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9443/10000)
  · exact ⟨(9342/10000),(9443/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9443/10000),(9500/10000),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg31 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 31 := by
  by_cases h0 : u≤(8690/10000)
  · exact ⟨(0/10000),(8690/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9182/10000)
  · exact ⟨(8690/10000),(9182/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9362/10000)
  · exact ⟨(9182/10000),(9362/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9460/10000)
  · exact ⟨(9362/10000),(9460/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9460/10000),(9500/10000),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
private theorem gridDeg32 (u : ℚ) (hl : 0≤u) (hh : u≤95/100) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q 32 := by
  by_cases h0 : u≤(8720/10000)
  · exact ⟨(0/10000),(8720/10000),by norm_num,by linarith only [hl],h0,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h1 : u≤(9204/10000)
  · exact ⟨(8720/10000),(9204/10000),by norm_num,le_of_not_ge h0,h1,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h2 : u≤(9380/10000)
  · exact ⟨(9204/10000),(9380/10000),by norm_num,le_of_not_ge h1,h2,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  by_cases h3 : u≤(9475/10000)
  · exact ⟨(9380/10000),(9475/10000),by norm_num,le_of_not_ge h2,h3,by norm_num,by norm_num [spectralGridCell,max_def]⟩
  exact ⟨(9475/10000),(9500/10000),by norm_num,le_of_not_ge h3,by linarith only [hh],by norm_num,by norm_num [spectralGridCell,max_def]⟩
theorem spectralGridCover (u : ℚ) (hl : 0≤u) (hh : u≤95/100) {i : ℕ}
    (hi : 2≤i) (hi' : i≤32) :
    ∃ p q : ℚ, 0≤p ∧ p≤u ∧ u≤q ∧ q≤95/100 ∧ spectralGridCell p q i := by
  interval_cases i
  · exact gridDeg2 u hl hh
  · exact gridDeg3 u hl hh
  · exact gridDeg4 u hl hh
  · exact gridDeg5 u hl hh
  · exact gridDeg6 u hl hh
  · exact gridDeg7 u hl hh
  · exact gridDeg8 u hl hh
  · exact gridDeg9 u hl hh
  · exact gridDeg10 u hl hh
  · exact gridDeg11 u hl hh
  · exact gridDeg12 u hl hh
  · exact gridDeg13 u hl hh
  · exact gridDeg14 u hl hh
  · exact gridDeg15 u hl hh
  · exact gridDeg16 u hl hh
  · exact gridDeg17 u hl hh
  · exact gridDeg18 u hl hh
  · exact gridDeg19 u hl hh
  · exact gridDeg20 u hl hh
  · exact gridDeg21 u hl hh
  · exact gridDeg22 u hl hh
  · exact gridDeg23 u hl hh
  · exact gridDeg24 u hl hh
  · exact gridDeg25 u hl hh
  · exact gridDeg26 u hl hh
  · exact gridDeg27 u hl hh
  · exact gridDeg28 u hl hh
  · exact gridDeg29 u hl hh
  · exact gridDeg30 u hl hh
  · exact gridDeg31 u hl hh
  · exact gridDeg32 u hl hh
theorem spectral_large_grid_modes {k s i : ℕ} (hk : 0<k) (hks : k+1<s)
    (hs : 400≤s) (hi : 2≤i) (hik : i≤k) (hi32 : i≤32) (hu : (k:ℚ)/s≤95/100)
    (hbig : 1≤spectralC k s*spectralHarmonicIndex k s i) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  obtain ⟨p,q,hp,hl,hh,_,hc⟩ := spectralGridCover ((k:ℚ)/s) (by positivity) hu hi hi32
  exact spectral_grid_cell hk hks hik hs hi p q hp hl hh hbig hc

#print axioms spectralGridCover
#print axioms spectral_large_grid_modes
end HTTrees
