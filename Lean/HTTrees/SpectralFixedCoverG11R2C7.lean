module
public import HTTrees.SpectralFixedCoverG11R2C7K0
public import HTTrees.SpectralFixedCoverG11R2C7K1
public import HTTrees.SpectralFixedCoverG11R2C7K2

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C7 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R2C7K0 gf11R2C7K1) gf11R2C7K2)
theorem gf11R2C7_ok : gf11R2C7.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) rootG11 := ⟨⟨gf11R2C7K0_ok,gf11R2C7K1_ok⟩,gf11R2C7K2_ok⟩
#print axioms gf11R2C7_ok
end HTTrees.SpectralCert
