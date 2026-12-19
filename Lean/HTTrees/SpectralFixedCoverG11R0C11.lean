module
public import HTTrees.SpectralFixedCoverG11R0C11K0
public import HTTrees.SpectralFixedCoverG11R0C11K1
public import HTTrees.SpectralFixedCoverG11R0C11K2
public import HTTrees.SpectralFixedCoverG11R0C11K3
public import HTTrees.SpectralFixedCoverG11R0C11K4

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C11 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 gf11R0C11K0 gf11R0C11K1) gf11R0C11K2) gf11R0C11K3) gf11R0C11K4)
theorem gf11R0C11_ok : gf11R0C11.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) rootG11 := ⟨⟨⟨⟨gf11R0C11K0_ok,gf11R0C11K1_ok⟩,gf11R0C11K2_ok⟩,gf11R0C11K3_ok⟩,gf11R0C11K4_ok⟩
#print axioms gf11R0C11_ok
end HTTrees.SpectralCert
