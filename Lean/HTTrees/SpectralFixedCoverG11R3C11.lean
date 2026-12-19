module
public import HTTrees.SpectralFixedCoverG11R3C11K0
public import HTTrees.SpectralFixedCoverG11R3C11K1
public import HTTrees.SpectralFixedCoverG11R3C11K2

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C11 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R3C11K0 gf11R3C11K1) gf11R3C11K2)
theorem gf11R3C11_ok : gf11R3C11.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) rootG11 := ⟨⟨gf11R3C11K0_ok,gf11R3C11K1_ok⟩,gf11R3C11K2_ok⟩
#print axioms gf11R3C11_ok
end HTTrees.SpectralCert
