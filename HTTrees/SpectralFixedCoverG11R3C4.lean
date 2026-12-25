module
public import HTTrees.SpectralFixedCoverG11R3C4K0
public import HTTrees.SpectralFixedCoverG11R3C4K1
public import HTTrees.SpectralFixedCoverG11R3C4K2

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C4 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R3C4K0 gf11R3C4K1) gf11R3C4K2)
theorem gf11R3C4_ok : gf11R3C4.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) rootG11 := ⟨⟨gf11R3C4K0_ok,gf11R3C4K1_ok⟩,gf11R3C4K2_ok⟩
#print axioms gf11R3C4_ok
end HTTrees.SpectralCert
