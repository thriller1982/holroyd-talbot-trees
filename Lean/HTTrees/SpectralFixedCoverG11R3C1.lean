module
public import HTTrees.SpectralFixedCoverG11R3C1K0
public import HTTrees.SpectralFixedCoverG11R3C1K1

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C1 : Cover (Fin 3) Bool := (.split 1 gf11R3C1K0 gf11R3C1K1)
theorem gf11R3C1_ok : gf11R3C1.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) rootG11 := ⟨gf11R3C1K0_ok,gf11R3C1K1_ok⟩
#print axioms gf11R3C1_ok
end HTTrees.SpectralCert
