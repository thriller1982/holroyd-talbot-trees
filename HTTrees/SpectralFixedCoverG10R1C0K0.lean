module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P0 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P0_ok :
    gf10R1C0P0.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : (((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((0/1),(1/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P1 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P1_ok :
    gf10R1C0P1.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : ((((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((1/16),(3/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P2 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P2_ok :
    gf10R1C0P2.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : ((((((rootG10.splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((3/32),(1/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P3 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P3_ok :
    gf10R1C0P3.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((1/8),(5/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P4 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P4_ok :
    gf10R1C0P4.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((5/32),(3/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P5 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P5_ok :
    gf10R1C0P5.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((3/16),(13/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P6 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P6_ok :
    gf10R1C0P6.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((13/64),(7/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P7 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P7_ok :
    gf10R1C0P7.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((7/32),(15/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P8 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P8_ok :
    gf10R1C0P8.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((15/64),(1/4)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K0 : Cover (Fin 2) Bool := (.split 0 (.split 0 gf10R1C0P0 (.split 0 gf10R1C0P1 gf10R1C0P2)) (.split 0 (.split 0 gf10R1C0P3 gf10R1C0P4) (.split 0 (.split 0 gf10R1C0P5 gf10R1C0P6) (.split 0 gf10R1C0P7 gf10R1C0P8))))
theorem gf10R1C0K0_ok : gf10R1C0K0.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((rootG10.splitLo 0).splitLo 0) := ⟨⟨gf10R1C0P0_ok,⟨gf10R1C0P1_ok,gf10R1C0P2_ok⟩⟩,⟨⟨gf10R1C0P3_ok,gf10R1C0P4_ok⟩,⟨⟨gf10R1C0P5_ok,gf10R1C0P6_ok⟩,⟨gf10R1C0P7_ok,gf10R1C0P8_ok⟩⟩⟩⟩
#print axioms gf10R1C0K0_ok
end HTTrees.SpectralCert
