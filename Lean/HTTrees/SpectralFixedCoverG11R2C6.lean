module
public import HTTrees.SpectralFixedCoverG11R2C6K0
public import HTTrees.SpectralFixedCoverG11R2C6K1
public import HTTrees.SpectralFixedCoverG11R2C6K2

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C6 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R2C6K0 gf11R2C6K1) gf11R2C6K2)
theorem gf11R2C6_ok : gf11R2C6.valid (fun B w=>(gf11TightChecker (dualRow 2) (23/50) (69/100)) B w=true) rootG11 := ⟨⟨gf11R2C6K0_ok,gf11R2C6K1_ok⟩,gf11R2C6K2_ok⟩
#print axioms gf11R2C6_ok
end HTTrees.SpectralCert
