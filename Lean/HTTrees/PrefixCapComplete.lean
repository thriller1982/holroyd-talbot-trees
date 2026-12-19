module

public import HTTrees.PrefixCapFiniteExtra
public import HTTrees.PrefixFiniteProof

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Standard conditional success cap (III) over the entire range k≥100. -/
theorem prefix_phi_cap_regular {k a i j : ℕ} {s : ℚ}
    (hk : 100 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9) (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)+s) H)) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment false a s i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H :=
  prefix_phi_cap_regular_from_checks hk ha hij hs0 hs6 (fun h => prefixRankCheck_regular hk h ha) hH hE

/-- Optional stronger penalty for a₀=2 and s=-4. -/
theorem prefix_phi_cap_strong {k i j : ℕ}
    (hk : 100 ≤ k) (hij : i+j ≤ 9)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)-4) H)) :
    phi (k-i) (2*k-2-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment true 2 (-4) i j/(k : ℚ))*phi (k-i) (2*k-2-i-j) H :=
  prefix_phi_cap_strong_from_checks hk hij (fun h => prefixRankCheck_regular hk h (by omega)) hH hE

#print axioms prefix_phi_cap_regular
#print axioms prefix_phi_cap_strong

end HTTrees.ForestAnalytic
