module
public import HTTrees.SpectralFixedCoverG10R0C0K0
public import HTTrees.SpectralFixedCoverG10R0C0K1
public import HTTrees.SpectralFixedCoverG10R0C0K2
public import HTTrees.SpectralFixedCoverG10R0C0K3
public import HTTrees.SpectralFixedCoverG10R0C0K4
public import HTTrees.SpectralFixedCoverG10R0C0K5
public import HTTrees.SpectralFixedCoverG10R0C0K6
public import HTTrees.SpectralFixedCoverG10R0C0K7
public import HTTrees.SpectralFixedCoverG10R0C0K8
public import HTTrees.SpectralFixedCoverG10R0C0K9
public import HTTrees.SpectralFixedCoverG10R0C0K10

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf10R0C0 : Cover (Fin 2) Bool := (.split 0 (.split 0 gf10R0C0K0 (.split 0 gf10R0C0K1 (.split 0 (.split 0 gf10R0C0K2 gf10R0C0K3) gf10R0C0K4))) (.split 0 (.split 0 (.split 0 gf10R0C0K5 gf10R0C0K6) (.split 0 gf10R0C0K7 gf10R0C0K8)) (.split 0 gf10R0C0K9 gf10R0C0K10)))
theorem gf10R0C0_ok : gf10R0C0.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) rootG10 := ⟨⟨gf10R0C0K0_ok,⟨gf10R0C0K1_ok,⟨⟨gf10R0C0K2_ok,gf10R0C0K3_ok⟩,gf10R0C0K4_ok⟩⟩⟩,⟨⟨⟨gf10R0C0K5_ok,gf10R0C0K6_ok⟩,⟨gf10R0C0K7_ok,gf10R0C0K8_ok⟩⟩,⟨gf10R0C0K9_ok,gf10R0C0K10_ok⟩⟩⟩
#print axioms gf10R0C0_ok
end HTTrees.SpectralCert
