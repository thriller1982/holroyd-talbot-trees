module
public import HTTrees.SpectralFixedCoverG11R2C4K0
public import HTTrees.SpectralFixedCoverG11R2C4K1
public import HTTrees.SpectralFixedCoverG11R2C4K2
public import HTTrees.SpectralFixedCoverG11R2C4K3

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C4 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R2C4K0 gf11R2C4K1) (.split 1 gf11R2C4K2 gf11R2C4K3))
theorem gf11R2C4_ok : gf11R2C4.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) rootG11 := ⟨⟨gf11R2C4K0_ok,gf11R2C4K1_ok⟩,⟨gf11R2C4K2_ok,gf11R2C4K3_ok⟩⟩
#print axioms gf11R2C4_ok
end HTTrees.SpectralCert
