module
public import HTTrees.SpectralFixedCoverG10R3C0K0
public import HTTrees.SpectralFixedCoverG10R3C0K1
public import HTTrees.SpectralFixedCoverG10R3C0K2
public import HTTrees.SpectralFixedCoverG10R3C0K3
public import HTTrees.SpectralFixedCoverG10R3C0K4
public import HTTrees.SpectralFixedCoverG10R3C0K5
public import HTTrees.SpectralFixedCoverG10R3C0K6
public import HTTrees.SpectralFixedCoverG10R3C0K7
public import HTTrees.SpectralFixedCoverG10R3C0K8
public import HTTrees.SpectralFixedCoverG10R3C0K9

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf10R3C0 : Cover (Fin 2) Bool := (.split 0 (.split 0 gf10R3C0K0 (.split 0 gf10R3C0K1 (.split 0 (.split 1 gf10R3C0K2 gf10R3C0K3) gf10R3C0K4))) (.split 0 (.split 0 gf10R3C0K5 gf10R3C0K6) (.split 0 (.split 0 gf10R3C0K7 gf10R3C0K8) gf10R3C0K9)))
theorem gf10R3C0_ok : gf10R3C0.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) rootG10 := ⟨⟨gf10R3C0K0_ok,⟨gf10R3C0K1_ok,⟨⟨gf10R3C0K2_ok,gf10R3C0K3_ok⟩,gf10R3C0K4_ok⟩⟩⟩,⟨⟨gf10R3C0K5_ok,gf10R3C0K6_ok⟩,⟨⟨gf10R3C0K7_ok,gf10R3C0K8_ok⟩,gf10R3C0K9_ok⟩⟩⟩
#print axioms gf10R3C0_ok
end HTTrees.SpectralCert
