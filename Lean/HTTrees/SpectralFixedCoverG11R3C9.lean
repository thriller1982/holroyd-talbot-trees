module
public import HTTrees.SpectralFixedCoverG11R3C9K0
public import HTTrees.SpectralFixedCoverG11R3C9K1

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C9 : Cover (Fin 3) Bool := (.split 1 gf11R3C9K0 gf11R3C9K1)
theorem gf11R3C9_ok : gf11R3C9.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) rootG11 := ⟨gf11R3C9K0_ok,gf11R3C9K1_ok⟩
#print axioms gf11R3C9_ok
end HTTrees.SpectralCert
