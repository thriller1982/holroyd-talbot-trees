module

public import HTTrees.SpectralGraphFinish
public import HTTrees.SpectralFixedCoverG10R0C0
public import HTTrees.SpectralFixedCoverG10R1C0
public import HTTrees.SpectralFixedCoverG10R2C0
public import HTTrees.SpectralFixedCoverG10R3C0
public import HTTrees.SpectralFixedCoverG11R0C0
public import HTTrees.SpectralFixedCoverG11R0C1
public import HTTrees.SpectralFixedCoverG11R0C2
public import HTTrees.SpectralFixedCoverG11R0C3
public import HTTrees.SpectralFixedCoverG11R0C4
public import HTTrees.SpectralFixedCoverG11R0C5
public import HTTrees.SpectralFixedCoverG11R0C6
public import HTTrees.SpectralFixedCoverG11R0C7
public import HTTrees.SpectralFixedCoverG11R0C8
public import HTTrees.SpectralFixedCoverG11R0C9
public import HTTrees.SpectralFixedCoverG11R0C10
public import HTTrees.SpectralFixedCoverG11R0C11
public import HTTrees.SpectralFixedCoverG11R1C0
public import HTTrees.SpectralFixedCoverG11R1C1
public import HTTrees.SpectralFixedCoverG11R1C2
public import HTTrees.SpectralFixedCoverG11R1C3
public import HTTrees.SpectralFixedCoverG11R1C4
public import HTTrees.SpectralFixedCoverG11R1C5
public import HTTrees.SpectralFixedCoverG11R1C6
public import HTTrees.SpectralFixedCoverG11R1C7
public import HTTrees.SpectralFixedCoverG11R1C8
public import HTTrees.SpectralFixedCoverG11R1C9
public import HTTrees.SpectralFixedCoverG11R1C10
public import HTTrees.SpectralFixedCoverG11R1C11
public import HTTrees.SpectralFixedCoverG11R2C0
public import HTTrees.SpectralFixedCoverG11R2C1
public import HTTrees.SpectralFixedCoverG11R2C2
public import HTTrees.SpectralFixedCoverG11R2C3
public import HTTrees.SpectralFixedCoverG11R2C4
public import HTTrees.SpectralFixedCoverG11R2C5
public import HTTrees.SpectralFixedCoverG11R2C6
public import HTTrees.SpectralFixedCoverG11R2C7
public import HTTrees.SpectralFixedCoverG11R2C8
public import HTTrees.SpectralFixedCoverG11R2C9
public import HTTrees.SpectralFixedCoverG11R2C10
public import HTTrees.SpectralFixedCoverG11R2C11
public import HTTrees.SpectralFixedCoverG11R3C0
public import HTTrees.SpectralFixedCoverG11R3C1
public import HTTrees.SpectralFixedCoverG11R3C2
public import HTTrees.SpectralFixedCoverG11R3C3
public import HTTrees.SpectralFixedCoverG11R3C4
public import HTTrees.SpectralFixedCoverG11R3C5
public import HTTrees.SpectralFixedCoverG11R3C6
public import HTTrees.SpectralFixedCoverG11R3C7
public import HTTrees.SpectralFixedCoverG11R3C8
public import HTTrees.SpectralFixedCoverG11R3C9
public import HTTrees.SpectralFixedCoverG11R3C10
public import HTTrees.SpectralFixedCoverG11R3C11

@[expose] public section

namespace HTTrees.Exterior

open SpectralCert Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem spectral_g10_tests : SpectralG10Tests := by
  intro i u v u0 u1 v0 v1
  let z : Fin 2 → ℚ := ![u,v]
  have hz : rootG10.Contains z := by
    intro k
    fin_cases k
    · exact ⟨u0,u1⟩
    · exact ⟨v0,v1⟩
  fin_cases i
  · change 0<g10 (dualRow 0) (z 0) (z 1)
    exact @gf10Cover_sound (dualRow 0) rootG10 gf10R0C0 gf10R0C0_ok z hz
  · change 0<g10 (dualRow 1) (z 0) (z 1)
    exact @gf10Cover_sound (dualRow 1) rootG10 gf10R1C0 gf10R1C0_ok z hz
  · change 0<g10 (dualRow 2) (z 0) (z 1)
    exact @gf10Cover_sound (dualRow 2) rootG10 gf10R2C0 gf10R2C0_ok z hz
  · change 0<g10 (dualRow 3) (z 0) (z 1)
    exact @gf10Cover_sound (dualRow 3) rootG10 gf10R3C0 gf10R3C0_ok z hz

theorem spectral_g11_tests : SpectralG11Tests := by
  intro i j z hz hf
  have eL (j : Fin 6) :
      ((Section8.j4[j.val]?.getD (0,0,0,0)).1:ℚ)/1000 = (![(43/100),(11/25),(9/20),(23/50),(47/100),(12/25)] : Fin 6→ℚ) j := by
    fin_cases j <;> decide +kernel
  have eU (j : Fin 6) :
      ((Section8.j4[j.val]?.getD (0,0,0,0)).2.1:ℚ)/1000 = (![(11/25),(9/20),(23/50),(47/100),(12/25),(489/1000)] : Fin 6→ℚ) j := by
    fin_cases j <;> decide +kernel
  have eG (j : Fin 6) :
      ((Section8.j4[j.val]?.getD (0,0,0,0)).2.2.1:ℚ)/1000 = (![(131/200),(133/200),(17/25),(69/100),(141/200),(18/25)] : Fin 6→ℚ) j := by
    fin_cases j <;> decide +kernel
  dsimp only
  rw [eL j,eU j,eG j]
  fin_cases i <;> fin_cases j
  · exact ⟨gf11TightCover_sound gf11R0C0_ok hz hf, gf11Cover_sound gf11R0C1_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R0C2_ok hz hf, gf11Cover_sound gf11R0C3_ok hz hf⟩
  · exact ⟨gf11Cover_sound gf11R0C4_ok hz hf, gf11Cover_sound gf11R0C5_ok hz hf⟩
  · exact ⟨gf11Cover_sound gf11R0C6_ok hz hf, gf11Cover_sound gf11R0C7_ok hz hf⟩
  · exact ⟨gf11Cover_sound gf11R0C8_ok hz hf, gf11Cover_sound gf11R0C9_ok hz hf⟩
  · exact ⟨gf11Cover_sound gf11R0C10_ok hz hf, gf11Cover_sound gf11R0C11_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C0_ok hz hf, gf11Cover_sound gf11R1C1_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C2_ok hz hf, gf11Cover_sound gf11R1C3_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C4_ok hz hf, gf11Cover_sound gf11R1C5_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C6_ok hz hf, gf11Cover_sound gf11R1C7_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C8_ok hz hf, gf11Cover_sound gf11R1C9_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R1C10_ok hz hf, gf11Cover_sound gf11R1C11_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R2C0_ok hz hf, gf11Cover_sound gf11R2C1_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R2C2_ok hz hf, gf11Cover_sound gf11R2C3_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R2C4_ok hz hf, gf11Cover_sound gf11R2C5_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R2C6_ok hz hf, gf11Cover_sound gf11R2C7_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R2C8_ok hz hf, gf11Cover_sound gf11R2C9_ok hz hf⟩
  · exact ⟨gf11Cover_sound gf11R2C10_ok hz hf, gf11Cover_sound gf11R2C11_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C0_ok hz hf, gf11TightCover_sound gf11R3C1_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C2_ok hz hf, gf11TightCover_sound gf11R3C3_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C4_ok hz hf, gf11TightCover_sound gf11R3C5_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C6_ok hz hf, gf11TightCover_sound gf11R3C7_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C8_ok hz hf, gf11TightCover_sound gf11R3C9_ok hz hf⟩
  · exact ⟨gf11TightCover_sound gf11R3C10_ok hz hf, gf11TightCover_sound gf11R3C11_ok hz hf⟩

#print axioms spectral_g10_tests
#print axioms spectral_g11_tests
end HTTrees.Exterior
