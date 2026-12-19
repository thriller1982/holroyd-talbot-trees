module
public import HTTrees.SpectralFixedCoverG11R1C2K0
public import HTTrees.SpectralFixedCoverG11R1C2K1
public import HTTrees.SpectralFixedCoverG11R1C2K2
public import HTTrees.SpectralFixedCoverG11R1C2K3
public import HTTrees.SpectralFixedCoverG11R1C2K4

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C2 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R1C2K0 (.split 1 gf11R1C2K1 gf11R1C2K2)) (.split 1 gf11R1C2K3 gf11R1C2K4))
theorem gf11R1C2_ok : gf11R1C2.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) rootG11 := ⟨⟨gf11R1C2K0_ok,⟨gf11R1C2K1_ok,gf11R1C2K2_ok⟩⟩,⟨gf11R1C2K3_ok,gf11R1C2K4_ok⟩⟩
#print axioms gf11R1C2_ok
end HTTrees.SpectralCert
