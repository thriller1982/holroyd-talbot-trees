module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P56 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P56_ok :
    gf10R1C0P56.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((13/32),(27/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P57 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P57_ok :
    gf10R1C0P57.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((13/32),(53/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P58 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P58_ok :
    gf10R1C0P58.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((13/32),(53/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P59 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P59_ok :
    gf10R1C0P59.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((53/128),(27/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P60 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P60_ok :
    gf10R1C0P60.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((27/64),(7/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P61 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P61_ok :
    gf10R1C0P61.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((27/64),(55/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P62 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P62_ok :
    gf10R1C0P62.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((55/128),(7/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K4 : Cover (Fin 2) Bool := (.split 0 (.split 1 gf10R1C0P56 (.split 0 (.split 1 gf10R1C0P57 gf10R1C0P58) gf10R1C0P59)) (.split 1 gf10R1C0P60 (.split 0 gf10R1C0P61 gf10R1C0P62)))
theorem gf10R1C0K4_ok : gf10R1C0K4.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := ⟨⟨gf10R1C0P56_ok,⟨⟨gf10R1C0P57_ok,gf10R1C0P58_ok⟩,gf10R1C0P59_ok⟩⟩,⟨gf10R1C0P60_ok,⟨gf10R1C0P61_ok,gf10R1C0P62_ok⟩⟩⟩
#print axioms gf10R1C0K4_ok
end HTTrees.SpectralCert
