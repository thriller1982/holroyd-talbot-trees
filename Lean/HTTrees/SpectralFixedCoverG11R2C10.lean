module
public import HTTrees.SpectralFixedCoverG11R2C10K0
public import HTTrees.SpectralFixedCoverG11R2C10K1
public import HTTrees.SpectralFixedCoverG11R2C10K2
public import HTTrees.SpectralFixedCoverG11R2C10K3
public import HTTrees.SpectralFixedCoverG11R2C10K4
public import HTTrees.SpectralFixedCoverG11R2C10K5
public import HTTrees.SpectralFixedCoverG11R2C10K6
public import HTTrees.SpectralFixedCoverG11R2C10K7
public import HTTrees.SpectralFixedCoverG11R2C10K8
public import HTTrees.SpectralFixedCoverG11R2C10K9
public import HTTrees.SpectralFixedCoverG11R2C10K10
public import HTTrees.SpectralFixedCoverG11R2C10K11
public import HTTrees.SpectralFixedCoverG11R2C10K12
public import HTTrees.SpectralFixedCoverG11R2C10K13
public import HTTrees.SpectralFixedCoverG11R2C10K14

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C10K0 (.split 0 (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R2C10K1 gf11R2C10K2) gf11R2C10K3) gf11R2C10K4) gf11R2C10K5) gf11R2C10K6) gf11R2C10K7)) (.split 1 gf11R2C10K8 gf11R2C10K9)) (.split 0 gf11R2C10K10 (.split 1 gf11R2C10K11 gf11R2C10K12))) (.split 0 gf11R2C10K13 gf11R2C10K14))
theorem gf11R2C10_ok : gf11R2C10.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) rootG11 := ⟨⟨⟨⟨gf11R2C10K0_ok,⟨⟨⟨⟨⟨⟨gf11R2C10K1_ok,gf11R2C10K2_ok⟩,gf11R2C10K3_ok⟩,gf11R2C10K4_ok⟩,gf11R2C10K5_ok⟩,gf11R2C10K6_ok⟩,gf11R2C10K7_ok⟩⟩,⟨gf11R2C10K8_ok,gf11R2C10K9_ok⟩⟩,⟨gf11R2C10K10_ok,⟨gf11R2C10K11_ok,gf11R2C10K12_ok⟩⟩⟩,⟨gf11R2C10K13_ok,gf11R2C10K14_ok⟩⟩
#print axioms gf11R2C10_ok
end HTTrees.SpectralCert
