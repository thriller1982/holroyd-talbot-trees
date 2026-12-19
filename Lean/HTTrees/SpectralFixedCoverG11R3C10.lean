module
public import HTTrees.SpectralFixedCoverG11R3C10K0
public import HTTrees.SpectralFixedCoverG11R3C10K1
public import HTTrees.SpectralFixedCoverG11R3C10K2
public import HTTrees.SpectralFixedCoverG11R3C10K3

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C10 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R3C10K0 gf11R3C10K1) gf11R3C10K2) gf11R3C10K3)
theorem gf11R3C10_ok : gf11R3C10.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) rootG11 := ⟨⟨⟨gf11R3C10K0_ok,gf11R3C10K1_ok⟩,gf11R3C10K2_ok⟩,gf11R3C10K3_ok⟩
#print axioms gf11R3C10_ok
end HTTrees.SpectralCert
