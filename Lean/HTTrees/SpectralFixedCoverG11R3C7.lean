module
public import HTTrees.SpectralFixedCoverG11R3C7K0

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C7 : Cover (Fin 3) Bool := gf11R3C7K0
theorem gf11R3C7_ok : gf11R3C7.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) rootG11 := gf11R3C7K0_ok
#print axioms gf11R3C7_ok
end HTTrees.SpectralCert
