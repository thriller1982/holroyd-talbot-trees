module

public import HTTrees.SpectralEpsilonGrid0
public import HTTrees.SpectralEpsilonGrid1
public import HTTrees.SpectralEpsilonGrid2
public import HTTrees.SpectralEpsilonGrid3
public import HTTrees.SpectralEpsilonGrid4
public import HTTrees.SpectralEpsilonGrid5
public import HTTrees.SpectralEpsilonGrid6

@[expose] public section

namespace HTTrees

theorem spectralEpsilonCover (u x : ℚ) (hl : 0 ≤ u) (hh : u ≤ 95/100) (hx : 1/400 ≤ x)
    (hx' : x ≤ 1/61) {i : ℕ} (hi : 2 ≤ i) (hi' : i < 70) :
    ∃ p q e f : ℚ, 0 ≤ p ∧ p ≤ u ∧ u ≤ q ∧ q ≤ 95/100 ∧
      0 ≤ e ∧ e ≤ x ∧ x ≤ f ∧ f ≤ 1/61 ∧ spectralEpsilonCell p q e f i := by
  by_cases h0 : x ≤ (383/85400)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover0 u hl hh hi hi'
    exact ⟨p,q,(1/400),(383/85400),hp,hu,hq,hq95,by norm_num,hx,h0,by norm_num,C⟩
  by_cases h1 : x ≤ (221/34160)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover1 u hl hh hi hi'
    exact ⟨p,q,(383/85400),(221/34160),hp,hu,hq,hq95,by norm_num,le_of_not_ge h0,h1,by norm_num,C⟩
  by_cases h2 : x ≤ (361/42700)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover2 u hl hh hi hi'
    exact ⟨p,q,(221/34160),(361/42700),hp,hu,hq,hq95,by norm_num,le_of_not_ge h1,h2,by norm_num,C⟩
  by_cases h3 : x ≤ (1783/170800)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover3 u hl hh hi hi'
    exact ⟨p,q,(361/42700),(1783/170800),hp,hu,hq,hq95,by norm_num,le_of_not_ge h2,h3,by norm_num,C⟩
  by_cases h4 : x ≤ (1061/85400)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover4 u hl hh hi hi'
    exact ⟨p,q,(1783/170800),(1061/85400),hp,hu,hq,hq95,by norm_num,le_of_not_ge h3,h4,by norm_num,C⟩
  by_cases h5 : x ≤ (2461/170800)
  · obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover5 u hl hh hi hi'
    exact ⟨p,q,(1061/85400),(2461/170800),hp,hu,hq,hq95,by norm_num,le_of_not_ge h4,h5,by norm_num,C⟩
  obtain ⟨p,q,hp,hu,hq,hq95,C⟩ := spectralEpsilonCover6 u hl hh hi hi'
  exact ⟨p,q,(2461/170800),(1/61),hp,hu,hq,hq95,by norm_num,le_of_not_ge h5,hx',by norm_num,C⟩
#print axioms spectralEpsilonCover
end HTTrees
