module
public import HTTrees.SpectralFixedCoverG11R2C0K0
public import HTTrees.SpectralFixedCoverG11R2C0K1
public import HTTrees.SpectralFixedCoverG11R2C0K2
public import HTTrees.SpectralFixedCoverG11R2C0K3
public import HTTrees.SpectralFixedCoverG11R2C0K4
public import HTTrees.SpectralFixedCoverG11R2C0K5
public import HTTrees.SpectralFixedCoverG11R2C0K6
public import HTTrees.SpectralFixedCoverG11R2C0K7
public import HTTrees.SpectralFixedCoverG11R2C0K8
public import HTTrees.SpectralFixedCoverG11R2C0K9
public import HTTrees.SpectralFixedCoverG11R2C0K10
public import HTTrees.SpectralFixedCoverG11R2C0K11
public import HTTrees.SpectralFixedCoverG11R2C0K12
public import HTTrees.SpectralFixedCoverG11R2C0K13
public import HTTrees.SpectralFixedCoverG11R2C0K14
public import HTTrees.SpectralFixedCoverG11R2C0K15
public import HTTrees.SpectralFixedCoverG11R2C0K16

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R2C0K0 (.split 1 gf11R2C0K1 (.split 0 gf11R2C0K2 (.split 0 gf11R2C0K3 (.split 1 (.split 0 gf11R2C0K4 gf11R2C0K5) (.split 0 gf11R2C0K6 gf11R2C0K7)))))) (.split 1 (.split 0 gf11R2C0K8 (.split 1 (.split 0 gf11R2C0K9 (.split 1 (.split 0 gf11R2C0K10 (.split 2 gf11R2C0K11 gf11R2C0K12)) (.split 0 gf11R2C0K13 gf11R2C0K14))) gf11R2C0K15)) gf11R2C0K16))
theorem gf11R2C0_ok : gf11R2C0.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) rootG11 := ⟨⟨gf11R2C0K0_ok,⟨gf11R2C0K1_ok,⟨gf11R2C0K2_ok,⟨gf11R2C0K3_ok,⟨⟨gf11R2C0K4_ok,gf11R2C0K5_ok⟩,⟨gf11R2C0K6_ok,gf11R2C0K7_ok⟩⟩⟩⟩⟩⟩,⟨⟨gf11R2C0K8_ok,⟨⟨gf11R2C0K9_ok,⟨⟨gf11R2C0K10_ok,⟨gf11R2C0K11_ok,gf11R2C0K12_ok⟩⟩,⟨gf11R2C0K13_ok,gf11R2C0K14_ok⟩⟩⟩,gf11R2C0K15_ok⟩⟩,gf11R2C0K16_ok⟩⟩
#print axioms gf11R2C0_ok
end HTTrees.SpectralCert
