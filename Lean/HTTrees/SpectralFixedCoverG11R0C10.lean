module
public import HTTrees.SpectralFixedCoverG11R0C10K0
public import HTTrees.SpectralFixedCoverG11R0C10K1
public import HTTrees.SpectralFixedCoverG11R0C10K2
public import HTTrees.SpectralFixedCoverG11R0C10K3
public import HTTrees.SpectralFixedCoverG11R0C10K4
public import HTTrees.SpectralFixedCoverG11R0C10K5
public import HTTrees.SpectralFixedCoverG11R0C10K6
public import HTTrees.SpectralFixedCoverG11R0C10K7
public import HTTrees.SpectralFixedCoverG11R0C10K8
public import HTTrees.SpectralFixedCoverG11R0C10K9
public import HTTrees.SpectralFixedCoverG11R0C10K10
public import HTTrees.SpectralFixedCoverG11R0C10K11
public import HTTrees.SpectralFixedCoverG11R0C10K12
public import HTTrees.SpectralFixedCoverG11R0C10K13

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C10 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 gf11R0C10K0 gf11R0C10K1) (.split 0 (.split 1 gf11R0C10K2 gf11R0C10K3) gf11R0C10K4)) (.split 1 gf11R0C10K5 gf11R0C10K6)) (.split 0 gf11R0C10K7 (.split 1 (.split 0 gf11R0C10K8 gf11R0C10K9) (.split 0 gf11R0C10K10 gf11R0C10K11)))) (.split 0 gf11R0C10K12 gf11R0C10K13))
theorem gf11R0C10_ok : gf11R0C10.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) rootG11 := ⟨⟨⟨⟨⟨gf11R0C10K0_ok,gf11R0C10K1_ok⟩,⟨⟨gf11R0C10K2_ok,gf11R0C10K3_ok⟩,gf11R0C10K4_ok⟩⟩,⟨gf11R0C10K5_ok,gf11R0C10K6_ok⟩⟩,⟨gf11R0C10K7_ok,⟨⟨gf11R0C10K8_ok,gf11R0C10K9_ok⟩,⟨gf11R0C10K10_ok,gf11R0C10K11_ok⟩⟩⟩⟩,⟨gf11R0C10K12_ok,gf11R0C10K13_ok⟩⟩
#print axioms gf11R0C10_ok
end HTTrees.SpectralCert
