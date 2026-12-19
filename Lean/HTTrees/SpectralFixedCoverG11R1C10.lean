module
public import HTTrees.SpectralFixedCoverG11R1C10K0
public import HTTrees.SpectralFixedCoverG11R1C10K1
public import HTTrees.SpectralFixedCoverG11R1C10K2
public import HTTrees.SpectralFixedCoverG11R1C10K3
public import HTTrees.SpectralFixedCoverG11R1C10K4
public import HTTrees.SpectralFixedCoverG11R1C10K5
public import HTTrees.SpectralFixedCoverG11R1C10K6
public import HTTrees.SpectralFixedCoverG11R1C10K7
public import HTTrees.SpectralFixedCoverG11R1C10K8
public import HTTrees.SpectralFixedCoverG11R1C10K9

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 1 (.split 0 gf11R1C10K0 gf11R1C10K1) (.split 0 (.split 1 (.split 0 (.split 1 gf11R1C10K2 gf11R1C10K3) gf11R1C10K4) gf11R1C10K5) gf11R1C10K6)) (.split 0 gf11R1C10K7 gf11R1C10K8)) gf11R1C10K9)
theorem gf11R1C10_ok : gf11R1C10.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) rootG11 := ⟨⟨⟨⟨gf11R1C10K0_ok,gf11R1C10K1_ok⟩,⟨⟨⟨⟨gf11R1C10K2_ok,gf11R1C10K3_ok⟩,gf11R1C10K4_ok⟩,gf11R1C10K5_ok⟩,gf11R1C10K6_ok⟩⟩,⟨gf11R1C10K7_ok,gf11R1C10K8_ok⟩⟩,gf11R1C10K9_ok⟩
#print axioms gf11R1C10_ok
end HTTrees.SpectralCert
