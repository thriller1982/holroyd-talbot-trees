module

public import HTTrees.SpectralFixedPoint

@[expose] public section

namespace HTTrees.SpectralCert

def floorRatio (u v : ℤ) : ℤ := if v < 0 then (-u)/(-v) else u/v

private theorem floorRatio_aux (u v : ℤ) (hv : 0≤v) :
    u/v=⌊(u:ℚ)/(v:ℚ)⌋ := by
  let n := v.toNat
  have E : (n:ℤ)=v := Int.toNat_of_nonneg hv
  have D : (n:ℚ)=(v:ℚ) := by exact_mod_cast E
  simpa only [E,D] using (Rat.floor_intCast_div_natCast u n).symm

theorem floorRatio_eq (u v : ℤ) : floorRatio u v=⌊(u:ℚ)/(v:ℚ)⌋ := by
  unfold floorRatio
  split
  · rename_i h
    rw [floorRatio_aux _ _ (by omega),Int.cast_neg,Int.cast_neg,neg_div_neg_eq]
  · rename_i h
    exact floorRatio_aux _ _ (by omega)

def inverseColumns (a : Fixed) : Fixed :=
  (floorRatio ((precision:ℤ)*(precision:ℤ)) a.2, 
    -floorRatio (-((precision:ℤ)*(precision:ℤ))) a.1)

theorem inverseColumns_eq (a : Fixed) : inverseColumns a=fixedInv a := by
  have E (u : ℤ) : (fixedVal u)⁻¹*(precision:ℚ)=((precision:ℤ)*(precision:ℤ):ℤ)/(u:ℚ) := by
    unfold fixedVal
    push_cast
    rw [inv_div]
    by_cases h : (u:ℚ)=0
    · simp [h]
    field_simp [h]
  unfold inverseColumns fixedInv fixedOut iinv fixedIvl fixedLo fixedHi
  congr 1
  · rw [floorRatio_eq]
    change _ = ⌊(fixedVal a.2)⁻¹*(precision:ℚ)⌋
    rw [E]
  · rw [floorRatio_eq,← Int.ceil_neg]
    change _ = ⌈(fixedVal a.1)⁻¹*(precision:ℚ)⌉
    rw [E,Int.cast_neg,neg_div,neg_neg]

#print axioms inverseColumns_eq
end HTTrees.SpectralCert
