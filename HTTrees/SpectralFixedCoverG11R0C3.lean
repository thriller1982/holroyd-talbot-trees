module
public import HTTrees.SpectralFixedCoverG11R0C3K0
public import HTTrees.SpectralFixedCoverG11R0C3K1
public import HTTrees.SpectralFixedCoverG11R0C3K2

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C3 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R0C3K0 gf11R0C3K1) gf11R0C3K2)
theorem gf11R0C3_ok : gf11R0C3.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) rootG11 := ⟨⟨gf11R0C3K0_ok,gf11R0C3K1_ok⟩,gf11R0C3K2_ok⟩
#print axioms gf11R0C3_ok
end HTTrees.SpectralCert
