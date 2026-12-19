module

public import HTTrees.TreeJ2Dyadic
public import HTTrees.TreeJ2ProtectedDomains
public import HTTrees.ExteriorRankAtAddition
public import HTTrees.TreeDegreeCap

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

/-- Scalar assembly of the four cuts in the first-covector jump. -/
theorem j2_assemble_cuts (A B C D : ℚ→ℚ)
    (mA : Monotone A) (mB : Monotone B) (mC : Monotone C) (_mD : Monotone D)
    {y x₀ x₁ v w U I e Q Y : ℚ}
    (hLower : (489/1000:ℚ)≤y+x₁+U)
    (hI : x₀+v=U+I)
    (hQ : max Q Y ≤ y+x₀+x₁+v+w)
    {c₀ s h t : ℚ}
    (hc₀ : 0≤c₀ ∧ c₀≤1) (hs : 0≤s ∧ s≤1) (hh : 0≤h ∧ h≤1) (ht : 0≤t ∧ t≤1)
    (hY : y≤A c₀) (hW : w≤D (1-c₀))
    (h₀ : x₀≤B s) (h₁ : x₁≤C s) (hV : v≤B (1-s))
    (hU : U≤B h+e) (hInt : I≤B (1-h))
    (hX : x₁+U≤B t+C t+e) (hW' : w≤D (1-t)+e) (hWh : w≤D (1-h)+e)
    (he : 0≤e) :
    ∃ c : ℚ, 0≤h ∧ h≤c ∧ c≤1 ∧ 0≤s ∧ s≤1 ∧
      (489/1000:ℚ)≤y+B c+C c+e ∧ y≤A c ∧
      x₀≤B s ∧ x₁≤C s ∧ v≤B (1-s) ∧
      x₀+v≤B h+B (1-h)+e ∧ (489/1000:ℚ)≤y+x₁+B h+e ∧
      max Q Y ≤ y+x₀+x₁+v+D (1-c)+e := by
  let c := max c₀ (max h t)
  have hc : c≤1 := max_le hc₀.2 (max_le hh.2 ht.2)
  have hhc : h≤c := (le_max_left h t).trans (le_max_right c₀ _)
  have htc : t≤c := (le_max_right h t).trans (le_max_right c₀ _)
  have hy : y≤A c := hY.trans (mA (le_max_left _ _))
  have BX := mB htc
  have CX := mC htc
  have WD : w≤D (1-c)+e := by
    rcases le_total c₀ (max h t) with H|H
    · rcases le_total h t with J|J
      · simpa only [c,max_eq_right H,max_eq_right J] using hW'
      · simpa only [c,max_eq_right H,max_eq_left J] using hWh
    · simpa only [c,max_eq_left H] using hW.trans (le_add_of_nonneg_right he)
  exact ⟨c,hh.1,hhc,hc,hs.1,hs.2,by linarith only [hLower,hX,BX,CX],hy,h₀,h₁,hV,
    by linarith only [hI,hU,hInt],by linarith only [hLower,hU],by linarith only [hQ,WD]⟩

#print axioms j2_assemble_cuts

end HTTrees.Exterior
