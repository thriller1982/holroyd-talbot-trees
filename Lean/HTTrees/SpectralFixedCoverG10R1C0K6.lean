module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P78 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P78_ok :
    gf10R1C0P78.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((1/2),(33/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P79 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P79_ok :
    gf10R1C0P79.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((1/2),(65/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P80 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P80_ok :
    gf10R1C0P80.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((65/128),(33/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P81 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P81_ok :
    gf10R1C0P81.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((33/64),(17/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P82 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P82_ok :
    gf10R1C0P82.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((33/64),(67/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P83 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P83_ok :
    gf10R1C0P83.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((67/128),(17/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P84 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P84_ok :
    gf10R1C0P84.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 2)) = ![((17/32),(35/64)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P85 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P85_ok :
    gf10R1C0P85.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 2)) = ![((17/32),(35/64)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P86 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P86_ok :
    gf10R1C0P86.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((17/32),(69/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P87 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P87_ok :
    gf10R1C0P87.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((69/128),(35/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P88 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P88_ok :
    gf10R1C0P88.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((35/64),(71/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P89 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P89_ok :
    gf10R1C0P89.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((35/64),(71/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P90 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P90_ok :
    gf10R1C0P90.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((35/64),(71/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P91 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P91_ok :
    gf10R1C0P91.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((71/128),(9/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P92 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P92_ok :
    gf10R1C0P92.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((71/128),(9/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K6 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 1 gf10R1C0P78 (.split 0 gf10R1C0P79 gf10R1C0P80)) (.split 1 gf10R1C0P81 (.split 0 gf10R1C0P82 gf10R1C0P83))) (.split 0 (.split 1 (.split 1 gf10R1C0P84 gf10R1C0P85) (.split 0 gf10R1C0P86 gf10R1C0P87)) (.split 0 (.split 1 gf10R1C0P88 (.split 1 gf10R1C0P89 gf10R1C0P90)) (.split 1 gf10R1C0P91 gf10R1C0P92))))
theorem gf10R1C0K6_ok : gf10R1C0K6.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R1C0P78_ok,⟨gf10R1C0P79_ok,gf10R1C0P80_ok⟩⟩,⟨gf10R1C0P81_ok,⟨gf10R1C0P82_ok,gf10R1C0P83_ok⟩⟩⟩,⟨⟨⟨gf10R1C0P84_ok,gf10R1C0P85_ok⟩,⟨gf10R1C0P86_ok,gf10R1C0P87_ok⟩⟩,⟨⟨gf10R1C0P88_ok,⟨gf10R1C0P89_ok,gf10R1C0P90_ok⟩⟩,⟨gf10R1C0P91_ok,gf10R1C0P92_ok⟩⟩⟩⟩
#print axioms gf10R1C0K6_ok
end HTTrees.SpectralCert
