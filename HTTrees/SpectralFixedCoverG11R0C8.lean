module
public import HTTrees.SpectralFixedCoverG11R0C8K0
public import HTTrees.SpectralFixedCoverG11R0C8K1
public import HTTrees.SpectralFixedCoverG11R0C8K2
public import HTTrees.SpectralFixedCoverG11R0C8K3
public import HTTrees.SpectralFixedCoverG11R0C8K4
public import HTTrees.SpectralFixedCoverG11R0C8K5
public import HTTrees.SpectralFixedCoverG11R0C8K6

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R0C8K0 gf11R0C8K1) (.split 0 gf11R0C8K2 (.split 1 gf11R0C8K3 gf11R0C8K4))) (.split 0 gf11R0C8K5 gf11R0C8K6))
theorem gf11R0C8_ok : gf11R0C8.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) rootG11 := ⟨⟨⟨gf11R0C8K0_ok,gf11R0C8K1_ok⟩,⟨gf11R0C8K2_ok,⟨gf11R0C8K3_ok,gf11R0C8K4_ok⟩⟩⟩,⟨gf11R0C8K5_ok,gf11R0C8K6_ok⟩⟩
#print axioms gf11R0C8_ok
end HTTrees.SpectralCert
