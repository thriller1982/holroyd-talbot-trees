module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P65 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P65_ok :
    gf10R3C0P65.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((1/2),(33/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P66 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P66_ok :
    gf10R3C0P66.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((33/64),(17/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P67 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P67_ok :
    gf10R3C0P67.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((17/32),(35/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P68 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P68_ok :
    gf10R3C0P68.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((35/64),(9/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P69 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P69_ok :
    gf10R3C0P69.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((9/16),(37/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P70 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P70_ok :
    gf10R3C0P70.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((37/64),(19/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P71 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P71_ok :
    gf10R3C0P71.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((19/32),(77/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P72 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P72_ok :
    gf10R3C0P72.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((77/128),(39/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P73 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P73_ok :
    gf10R3C0P73.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((39/64),(79/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P74 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P74_ok :
    gf10R3C0P74.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((79/128),(5/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K5 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 gf10R3C0P65 gf10R3C0P66) (.split 0 gf10R3C0P67 gf10R3C0P68)) (.split 0 (.split 0 gf10R3C0P69 gf10R3C0P70) (.split 0 (.split 0 gf10R3C0P71 gf10R3C0P72) (.split 0 gf10R3C0P73 gf10R3C0P74))))
theorem gf10R3C0K5_ok : gf10R3C0K5.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((rootG10.splitHi 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R3C0P65_ok,gf10R3C0P66_ok⟩,⟨gf10R3C0P67_ok,gf10R3C0P68_ok⟩⟩,⟨⟨gf10R3C0P69_ok,gf10R3C0P70_ok⟩,⟨⟨gf10R3C0P71_ok,gf10R3C0P72_ok⟩,⟨gf10R3C0P73_ok,gf10R3C0P74_ok⟩⟩⟩⟩
#print axioms gf10R3C0K5_ok
end HTTrees.SpectralCert
