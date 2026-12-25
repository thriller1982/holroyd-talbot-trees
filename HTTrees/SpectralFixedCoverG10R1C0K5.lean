module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P63 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P63_ok :
    gf10R1C0P63.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((7/16),(29/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P64 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P64_ok :
    gf10R1C0P64.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((7/16),(57/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P65 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P65_ok :
    gf10R1C0P65.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((57/128),(29/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P66 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P66_ok :
    gf10R1C0P66.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((29/64),(15/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P67 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P67_ok :
    gf10R1C0P67.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((29/64),(59/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P68 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P68_ok :
    gf10R1C0P68.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((59/128),(15/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P69 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P69_ok :
    gf10R1C0P69.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((59/128),(15/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P70 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P70_ok :
    gf10R1C0P70.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((15/32),(31/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P71 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P71_ok :
    gf10R1C0P71.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((15/32),(61/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P72 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P72_ok :
    gf10R1C0P72.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((15/32),(61/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P73 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P73_ok :
    gf10R1C0P73.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((61/128),(31/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P74 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P74_ok :
    gf10R1C0P74.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((61/128),(31/64)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P75 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P75_ok :
    gf10R1C0P75.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((31/64),(1/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P76 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P76_ok :
    gf10R1C0P76.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((31/64),(63/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P77 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P77_ok :
    gf10R1C0P77.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((63/128),(1/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K5 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 1 gf10R1C0P63 (.split 0 gf10R1C0P64 gf10R1C0P65)) (.split 1 gf10R1C0P66 (.split 0 gf10R1C0P67 (.split 1 gf10R1C0P68 gf10R1C0P69)))) (.split 0 (.split 1 gf10R1C0P70 (.split 0 (.split 1 gf10R1C0P71 gf10R1C0P72) (.split 1 gf10R1C0P73 gf10R1C0P74))) (.split 1 gf10R1C0P75 (.split 0 gf10R1C0P76 gf10R1C0P77))))
theorem gf10R1C0K5_ok : gf10R1C0K5.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0) := ⟨⟨⟨gf10R1C0P63_ok,⟨gf10R1C0P64_ok,gf10R1C0P65_ok⟩⟩,⟨gf10R1C0P66_ok,⟨gf10R1C0P67_ok,⟨gf10R1C0P68_ok,gf10R1C0P69_ok⟩⟩⟩⟩,⟨⟨gf10R1C0P70_ok,⟨⟨gf10R1C0P71_ok,gf10R1C0P72_ok⟩,⟨gf10R1C0P73_ok,gf10R1C0P74_ok⟩⟩⟩,⟨gf10R1C0P75_ok,⟨gf10R1C0P76_ok,gf10R1C0P77_ok⟩⟩⟩⟩
#print axioms gf10R1C0K5_ok
end HTTrees.SpectralCert
