module
public import HTTrees.SpectralFixedCoverG11R0C2K0
public import HTTrees.SpectralFixedCoverG11R0C2K1
public import HTTrees.SpectralFixedCoverG11R0C2K2
public import HTTrees.SpectralFixedCoverG11R0C2K3
public import HTTrees.SpectralFixedCoverG11R0C2K4
public import HTTrees.SpectralFixedCoverG11R0C2K5

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C2 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R0C2K0 (.split 0 gf11R0C2K1 (.split 1 gf11R0C2K2 gf11R0C2K3))) (.split 1 gf11R0C2K4 gf11R0C2K5))
theorem gf11R0C2_ok : gf11R0C2.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) rootG11 := ⟨⟨gf11R0C2K0_ok,⟨gf11R0C2K1_ok,⟨gf11R0C2K2_ok,gf11R0C2K3_ok⟩⟩⟩,⟨gf11R0C2K4_ok,gf11R0C2K5_ok⟩⟩
#print axioms gf11R0C2_ok
end HTTrees.SpectralCert
