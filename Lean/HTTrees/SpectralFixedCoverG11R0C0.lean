module
public import HTTrees.SpectralFixedCoverG11R0C0K0
public import HTTrees.SpectralFixedCoverG11R0C0K1
public import HTTrees.SpectralFixedCoverG11R0C0K2
public import HTTrees.SpectralFixedCoverG11R0C0K3
public import HTTrees.SpectralFixedCoverG11R0C0K4
public import HTTrees.SpectralFixedCoverG11R0C0K5
public import HTTrees.SpectralFixedCoverG11R0C0K6
public import HTTrees.SpectralFixedCoverG11R0C0K7
public import HTTrees.SpectralFixedCoverG11R0C0K8
public import HTTrees.SpectralFixedCoverG11R0C0K9
public import HTTrees.SpectralFixedCoverG11R0C0K10
public import HTTrees.SpectralFixedCoverG11R0C0K11
public import HTTrees.SpectralFixedCoverG11R0C0K12
public import HTTrees.SpectralFixedCoverG11R0C0K13
public import HTTrees.SpectralFixedCoverG11R0C0K14
public import HTTrees.SpectralFixedCoverG11R0C0K15
public import HTTrees.SpectralFixedCoverG11R0C0K16
public import HTTrees.SpectralFixedCoverG11R0C0K17
public import HTTrees.SpectralFixedCoverG11R0C0K18
public import HTTrees.SpectralFixedCoverG11R0C0K19
public import HTTrees.SpectralFixedCoverG11R0C0K20
public import HTTrees.SpectralFixedCoverG11R0C0K21
public import HTTrees.SpectralFixedCoverG11R0C0K22
public import HTTrees.SpectralFixedCoverG11R0C0K23
public import HTTrees.SpectralFixedCoverG11R0C0K24
public import HTTrees.SpectralFixedCoverG11R0C0K25
public import HTTrees.SpectralFixedCoverG11R0C0K26
public import HTTrees.SpectralFixedCoverG11R0C0K27
public import HTTrees.SpectralFixedCoverG11R0C0K28
public import HTTrees.SpectralFixedCoverG11R0C0K29
public import HTTrees.SpectralFixedCoverG11R0C0K30
public import HTTrees.SpectralFixedCoverG11R0C0K31
public import HTTrees.SpectralFixedCoverG11R0C0K32
public import HTTrees.SpectralFixedCoverG11R0C0K33
public import HTTrees.SpectralFixedCoverG11R0C0K34
public import HTTrees.SpectralFixedCoverG11R0C0K35
public import HTTrees.SpectralFixedCoverG11R0C0K36
public import HTTrees.SpectralFixedCoverG11R0C0K37

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0 : Cover (Fin 3) Bool := (.split 1 (.split 1 gf11R0C0K0 (.split 0 gf11R0C0K1 (.split 1 (.split 0 gf11R0C0K2 (.split 1 (.split 0 gf11R0C0K3 gf11R0C0K4) (.split 0 (.split 2 gf11R0C0K5 (.split 1 gf11R0C0K6 gf11R0C0K7)) (.split 1 (.split 2 gf11R0C0K8 gf11R0C0K9) (.split 2 (.split 0 gf11R0C0K10 gf11R0C0K11) gf11R0C0K12))))) (.split 0 gf11R0C0K13 (.split 1 (.split 0 (.split 2 gf11R0C0K14 (.split 0 gf11R0C0K15 (.split 1 gf11R0C0K16 gf11R0C0K17))) (.split 2 (.split 0 (.split 1 gf11R0C0K18 gf11R0C0K19) (.split 2 (.split 1 gf11R0C0K20 gf11R0C0K21) gf11R0C0K22)) gf11R0C0K23)) (.split 0 (.split 2 gf11R0C0K24 (.split 0 gf11R0C0K25 gf11R0C0K26)) (.split 2 (.split 0 gf11R0C0K27 (.split 1 gf11R0C0K28 gf11R0C0K29)) gf11R0C0K30))))))) (.split 1 (.split 0 gf11R0C0K31 (.split 1 (.split 0 gf11R0C0K32 (.split 1 (.split 0 gf11R0C0K33 gf11R0C0K34) gf11R0C0K35)) gf11R0C0K36)) gf11R0C0K37))
theorem gf11R0C0_ok : gf11R0C0.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) rootG11 := ⟨⟨gf11R0C0K0_ok,⟨gf11R0C0K1_ok,⟨⟨gf11R0C0K2_ok,⟨⟨gf11R0C0K3_ok,gf11R0C0K4_ok⟩,⟨⟨gf11R0C0K5_ok,⟨gf11R0C0K6_ok,gf11R0C0K7_ok⟩⟩,⟨⟨gf11R0C0K8_ok,gf11R0C0K9_ok⟩,⟨⟨gf11R0C0K10_ok,gf11R0C0K11_ok⟩,gf11R0C0K12_ok⟩⟩⟩⟩⟩,⟨gf11R0C0K13_ok,⟨⟨⟨gf11R0C0K14_ok,⟨gf11R0C0K15_ok,⟨gf11R0C0K16_ok,gf11R0C0K17_ok⟩⟩⟩,⟨⟨⟨gf11R0C0K18_ok,gf11R0C0K19_ok⟩,⟨⟨gf11R0C0K20_ok,gf11R0C0K21_ok⟩,gf11R0C0K22_ok⟩⟩,gf11R0C0K23_ok⟩⟩,⟨⟨gf11R0C0K24_ok,⟨gf11R0C0K25_ok,gf11R0C0K26_ok⟩⟩,⟨⟨gf11R0C0K27_ok,⟨gf11R0C0K28_ok,gf11R0C0K29_ok⟩⟩,gf11R0C0K30_ok⟩⟩⟩⟩⟩⟩⟩,⟨⟨gf11R0C0K31_ok,⟨⟨gf11R0C0K32_ok,⟨⟨gf11R0C0K33_ok,gf11R0C0K34_ok⟩,gf11R0C0K35_ok⟩⟩,gf11R0C0K36_ok⟩⟩,gf11R0C0K37_ok⟩⟩
#print axioms gf11R0C0_ok
end HTTrees.SpectralCert
