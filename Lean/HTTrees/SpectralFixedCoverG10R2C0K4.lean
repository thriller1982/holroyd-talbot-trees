module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P60 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P60_ok :
    gf10R2C0P60.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((1/2),(33/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P61 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P61_ok :
    gf10R2C0P61.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((1/2),(65/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P62 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P62_ok :
    gf10R2C0P62.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((65/128),(33/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P63 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P63_ok :
    gf10R2C0P63.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((33/64),(17/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P64 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P64_ok :
    gf10R2C0P64.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((33/64),(67/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P65 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P65_ok :
    gf10R2C0P65.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((67/128),(17/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P66 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P66_ok :
    gf10R2C0P66.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((17/32),(69/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P67 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P67_ok :
    gf10R2C0P67.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((69/128),(35/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P68 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P68_ok :
    gf10R2C0P68.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((35/64),(71/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P69 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P69_ok :
    gf10R2C0P69.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((35/64),(71/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P70 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P70_ok :
    gf10R2C0P70.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((71/128),(9/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P71 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P71_ok :
    gf10R2C0P71.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((71/128),(9/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K4 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 1 gf10R2C0P60 (.split 0 gf10R2C0P61 gf10R2C0P62)) (.split 1 gf10R2C0P63 (.split 0 gf10R2C0P64 gf10R2C0P65))) (.split 0 (.split 0 gf10R2C0P66 gf10R2C0P67) (.split 0 (.split 1 gf10R2C0P68 gf10R2C0P69) (.split 1 gf10R2C0P70 gf10R2C0P71))))
theorem gf10R2C0K4_ok : gf10R2C0K4.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R2C0P60_ok,⟨gf10R2C0P61_ok,gf10R2C0P62_ok⟩⟩,⟨gf10R2C0P63_ok,⟨gf10R2C0P64_ok,gf10R2C0P65_ok⟩⟩⟩,⟨⟨gf10R2C0P66_ok,gf10R2C0P67_ok⟩,⟨⟨gf10R2C0P68_ok,gf10R2C0P69_ok⟩,⟨gf10R2C0P70_ok,gf10R2C0P71_ok⟩⟩⟩⟩
#print axioms gf10R2C0K4_ok
end HTTrees.SpectralCert
