module
public import HTTrees.SpectralFixedCoverG11R3C3K0

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C3 : Cover (Fin 3) Bool := gf11R3C3K0
theorem gf11R3C3_ok : gf11R3C3.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (133/200)) B w=true) rootG11 := gf11R3C3K0_ok
#print axioms gf11R3C3_ok
end HTTrees.SpectralCert
