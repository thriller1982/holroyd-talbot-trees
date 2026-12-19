module
public import HTTrees.SpectralFixedCoverG11R0C1K0
public import HTTrees.SpectralFixedCoverG11R0C1K1
public import HTTrees.SpectralFixedCoverG11R0C1K2

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C1 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R0C1K0 gf11R0C1K1) gf11R0C1K2)
theorem gf11R0C1_ok : gf11R0C1.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) rootG11 := ⟨⟨gf11R0C1K0_ok,gf11R0C1K1_ok⟩,gf11R0C1K2_ok⟩
#print axioms gf11R0C1_ok
end HTTrees.SpectralCert
