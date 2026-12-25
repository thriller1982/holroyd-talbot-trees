module
public import HTTrees.SpectralFixedCoverG11R3C0K0
public import HTTrees.SpectralFixedCoverG11R3C0K1
public import HTTrees.SpectralFixedCoverG11R3C0K2
public import HTTrees.SpectralFixedCoverG11R3C0K3
public import HTTrees.SpectralFixedCoverG11R3C0K4
public import HTTrees.SpectralFixedCoverG11R3C0K5

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C0 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R3C0K0 gf11R3C0K1) (.split 1 (.split 0 gf11R3C0K2 (.split 1 gf11R3C0K3 gf11R3C0K4)) gf11R3C0K5))
theorem gf11R3C0_ok : gf11R3C0.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) rootG11 := ⟨⟨gf11R3C0K0_ok,gf11R3C0K1_ok⟩,⟨⟨gf11R3C0K2_ok,⟨gf11R3C0K3_ok,gf11R3C0K4_ok⟩⟩,gf11R3C0K5_ok⟩⟩
#print axioms gf11R3C0_ok
end HTTrees.SpectralCert
