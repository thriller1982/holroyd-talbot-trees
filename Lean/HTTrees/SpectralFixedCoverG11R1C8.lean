module
public import HTTrees.SpectralFixedCoverG11R1C8K0
public import HTTrees.SpectralFixedCoverG11R1C8K1
public import HTTrees.SpectralFixedCoverG11R1C8K2

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C8 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R1C8K0 gf11R1C8K1) gf11R1C8K2)
theorem gf11R1C8_ok : gf11R1C8.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) rootG11 := ⟨⟨gf11R1C8K0_ok,gf11R1C8K1_ok⟩,gf11R1C8K2_ok⟩
#print axioms gf11R1C8_ok
end HTTrees.SpectralCert
