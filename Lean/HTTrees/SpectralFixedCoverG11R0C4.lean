module
public import HTTrees.SpectralFixedCoverG11R0C4K0
public import HTTrees.SpectralFixedCoverG11R0C4K1
public import HTTrees.SpectralFixedCoverG11R0C4K2
public import HTTrees.SpectralFixedCoverG11R0C4K3
public import HTTrees.SpectralFixedCoverG11R0C4K4
public import HTTrees.SpectralFixedCoverG11R0C4K5
public import HTTrees.SpectralFixedCoverG11R0C4K6
public import HTTrees.SpectralFixedCoverG11R0C4K7
public import HTTrees.SpectralFixedCoverG11R0C4K8
public import HTTrees.SpectralFixedCoverG11R0C4K9
public import HTTrees.SpectralFixedCoverG11R0C4K10

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R0C4K0 gf11R0C4K1) (.split 0 gf11R0C4K2 (.split 1 (.split 1 gf11R0C4K3 gf11R0C4K4) (.split 0 gf11R0C4K5 (.split 1 gf11R0C4K6 gf11R0C4K7))))) (.split 0 gf11R0C4K8 (.split 1 gf11R0C4K9 gf11R0C4K10)))
theorem gf11R0C4_ok : gf11R0C4.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) rootG11 := ⟨⟨⟨gf11R0C4K0_ok,gf11R0C4K1_ok⟩,⟨gf11R0C4K2_ok,⟨⟨gf11R0C4K3_ok,gf11R0C4K4_ok⟩,⟨gf11R0C4K5_ok,⟨gf11R0C4K6_ok,gf11R0C4K7_ok⟩⟩⟩⟩⟩,⟨gf11R0C4K8_ok,⟨gf11R0C4K9_ok,gf11R0C4K10_ok⟩⟩⟩
#print axioms gf11R0C4_ok
end HTTrees.SpectralCert
