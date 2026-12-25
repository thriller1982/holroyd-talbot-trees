module
public import HTTrees.SpectralFixedCoverG11R0C5K0
public import HTTrees.SpectralFixedCoverG11R0C5K1
public import HTTrees.SpectralFixedCoverG11R0C5K2

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C5 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R0C5K0 gf11R0C5K1) gf11R0C5K2)
theorem gf11R0C5_ok : gf11R0C5.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (17/25)) B w=true) rootG11 := ⟨⟨gf11R0C5K0_ok,gf11R0C5K1_ok⟩,gf11R0C5K2_ok⟩
#print axioms gf11R0C5_ok
end HTTrees.SpectralCert
