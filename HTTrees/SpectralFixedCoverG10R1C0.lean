module
public import HTTrees.SpectralFixedCoverG10R1C0K0
public import HTTrees.SpectralFixedCoverG10R1C0K1
public import HTTrees.SpectralFixedCoverG10R1C0K2
public import HTTrees.SpectralFixedCoverG10R1C0K3
public import HTTrees.SpectralFixedCoverG10R1C0K4
public import HTTrees.SpectralFixedCoverG10R1C0K5
public import HTTrees.SpectralFixedCoverG10R1C0K6
public import HTTrees.SpectralFixedCoverG10R1C0K7
public import HTTrees.SpectralFixedCoverG10R1C0K8
public import HTTrees.SpectralFixedCoverG10R1C0K9
public import HTTrees.SpectralFixedCoverG10R1C0K10
public import HTTrees.SpectralFixedCoverG10R1C0K11

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf10R1C0 : Cover (Fin 2) Bool := (.split 0 (.split 0 gf10R1C0K0 (.split 0 (.split 0 gf10R1C0K1 gf10R1C0K2) (.split 0 (.split 0 gf10R1C0K3 gf10R1C0K4) gf10R1C0K5))) (.split 0 (.split 0 (.split 0 gf10R1C0K6 gf10R1C0K7) (.split 0 gf10R1C0K8 gf10R1C0K9)) (.split 0 gf10R1C0K10 gf10R1C0K11)))
theorem gf10R1C0_ok : gf10R1C0.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) rootG10 := ⟨⟨gf10R1C0K0_ok,⟨⟨gf10R1C0K1_ok,gf10R1C0K2_ok⟩,⟨⟨gf10R1C0K3_ok,gf10R1C0K4_ok⟩,gf10R1C0K5_ok⟩⟩⟩,⟨⟨⟨gf10R1C0K6_ok,gf10R1C0K7_ok⟩,⟨gf10R1C0K8_ok,gf10R1C0K9_ok⟩⟩,⟨gf10R1C0K10_ok,gf10R1C0K11_ok⟩⟩⟩
#print axioms gf10R1C0_ok
end HTTrees.SpectralCert
