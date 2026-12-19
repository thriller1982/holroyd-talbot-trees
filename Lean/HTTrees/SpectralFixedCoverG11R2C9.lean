module
public import HTTrees.SpectralFixedCoverG11R2C9K0
public import HTTrees.SpectralFixedCoverG11R2C9K1
public import HTTrees.SpectralFixedCoverG11R2C9K2
public import HTTrees.SpectralFixedCoverG11R2C9K3

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C9 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R2C9K0 gf11R2C9K1) gf11R2C9K2) gf11R2C9K3)
theorem gf11R2C9_ok : gf11R2C9.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) rootG11 := ⟨⟨⟨gf11R2C9K0_ok,gf11R2C9K1_ok⟩,gf11R2C9K2_ok⟩,gf11R2C9K3_ok⟩
#print axioms gf11R2C9_ok
end HTTrees.SpectralCert
