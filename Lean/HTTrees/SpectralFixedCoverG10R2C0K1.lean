module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P10 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P10_ok :
    gf10R2C0P10.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((1/4),(17/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P11 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P11_ok :
    gf10R2C0P11.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((1/4),(17/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P12 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P12_ok :
    gf10R2C0P12.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((17/64),(9/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P13 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P13_ok :
    gf10R2C0P13.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((17/64),(9/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P14 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P14_ok :
    gf10R2C0P14.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((9/32),(19/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P15 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P15_ok :
    gf10R2C0P15.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((9/32),(37/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P16 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P16_ok :
    gf10R2C0P16.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((37/128),(19/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P17 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P17_ok :
    gf10R2C0P17.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((19/64),(5/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P18 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P18_ok :
    gf10R2C0P18.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((19/64),(39/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P19 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P19_ok :
    gf10R2C0P19.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((39/128),(5/16)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P20 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P20_ok :
    gf10R2C0P20.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((39/128),(5/16)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K1 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 1 gf10R2C0P10 gf10R2C0P11) (.split 1 gf10R2C0P12 gf10R2C0P13)) (.split 0 (.split 1 gf10R2C0P14 (.split 0 gf10R2C0P15 gf10R2C0P16)) (.split 1 gf10R2C0P17 (.split 0 gf10R2C0P18 (.split 1 gf10R2C0P19 gf10R2C0P20)))))
theorem gf10R2C0K1_ok : gf10R2C0K1.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R2C0P10_ok,gf10R2C0P11_ok⟩,⟨gf10R2C0P12_ok,gf10R2C0P13_ok⟩⟩,⟨⟨gf10R2C0P14_ok,⟨gf10R2C0P15_ok,gf10R2C0P16_ok⟩⟩,⟨gf10R2C0P17_ok,⟨gf10R2C0P18_ok,⟨gf10R2C0P19_ok,gf10R2C0P20_ok⟩⟩⟩⟩⟩
#print axioms gf10R2C0K1_ok
end HTTrees.SpectralCert
