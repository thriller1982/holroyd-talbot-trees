module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P72 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P72_ok :
    gf10R2C0P72.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((9/16),(73/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P73 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P73_ok :
    gf10R2C0P73.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((9/16),(73/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P74 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P74_ok :
    gf10R2C0P74.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((73/128),(37/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P75 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P75_ok :
    gf10R2C0P75.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((73/128),(37/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P76 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P76_ok :
    gf10R2C0P76.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((37/64),(75/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P77 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P77_ok :
    gf10R2C0P77.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((37/64),(75/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P78 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P78_ok :
    gf10R2C0P78.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((75/128),(19/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P79 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P79_ok :
    gf10R2C0P79.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((75/128),(19/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P80 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P80_ok :
    gf10R2C0P80.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((19/32),(77/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P81 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P81_ok :
    gf10R2C0P81.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((19/32),(77/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P82 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P82_ok :
    gf10R2C0P82.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((77/128),(39/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P83 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P83_ok :
    gf10R2C0P83.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((77/128),(39/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P84 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P84_ok :
    gf10R2C0P84.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((39/64),(79/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P85 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P85_ok :
    gf10R2C0P85.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((39/64),(79/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P86 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P86_ok :
    gf10R2C0P86.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((79/128),(5/8)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P87 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P87_ok :
    gf10R2C0P87.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((79/128),(5/8)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K5 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R2C0P72 gf10R2C0P73) (.split 1 gf10R2C0P74 gf10R2C0P75)) (.split 0 (.split 1 gf10R2C0P76 gf10R2C0P77) (.split 1 gf10R2C0P78 gf10R2C0P79))) (.split 0 (.split 0 (.split 1 gf10R2C0P80 gf10R2C0P81) (.split 1 gf10R2C0P82 gf10R2C0P83)) (.split 0 (.split 1 gf10R2C0P84 gf10R2C0P85) (.split 1 gf10R2C0P86 gf10R2C0P87))))
theorem gf10R2C0K5_ok : gf10R2C0K5.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0) := ⟨⟨⟨⟨gf10R2C0P72_ok,gf10R2C0P73_ok⟩,⟨gf10R2C0P74_ok,gf10R2C0P75_ok⟩⟩,⟨⟨gf10R2C0P76_ok,gf10R2C0P77_ok⟩,⟨gf10R2C0P78_ok,gf10R2C0P79_ok⟩⟩⟩,⟨⟨⟨gf10R2C0P80_ok,gf10R2C0P81_ok⟩,⟨gf10R2C0P82_ok,gf10R2C0P83_ok⟩⟩,⟨⟨gf10R2C0P84_ok,gf10R2C0P85_ok⟩,⟨gf10R2C0P86_ok,gf10R2C0P87_ok⟩⟩⟩⟩
#print axioms gf10R2C0K5_ok
end HTTrees.SpectralCert
