module
public import HTTrees.SpectralFixedCoverG11R0C6K0
public import HTTrees.SpectralFixedCoverG11R0C6K1
public import HTTrees.SpectralFixedCoverG11R0C6K2
public import HTTrees.SpectralFixedCoverG11R0C6K3
public import HTTrees.SpectralFixedCoverG11R0C6K4
public import HTTrees.SpectralFixedCoverG11R0C6K5

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C6 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R0C6K0 gf11R0C6K1) (.split 0 gf11R0C6K2 (.split 1 gf11R0C6K3 gf11R0C6K4))) gf11R0C6K5)
theorem gf11R0C6_ok : gf11R0C6.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) rootG11 := ⟨⟨⟨gf11R0C6K0_ok,gf11R0C6K1_ok⟩,⟨gf11R0C6K2_ok,⟨gf11R0C6K3_ok,gf11R0C6K4_ok⟩⟩⟩,gf11R0C6K5_ok⟩
#print axioms gf11R0C6_ok
end HTTrees.SpectralCert
