module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P133 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P133_ok :
    gf10R3C0P133.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((7/8),(113/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P134 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P134_ok :
    gf10R3C0P134.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((113/128),(57/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P135 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P135_ok :
    gf10R3C0P135.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((57/64),(115/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P136 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P136_ok :
    gf10R3C0P136.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((115/128),(29/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P137 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P137_ok :
    gf10R3C0P137.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((29/32),(59/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P138 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P138_ok :
    gf10R3C0P138.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((59/64),(15/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P139 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P139_ok :
    gf10R3C0P139.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((15/16),(61/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P140 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P140_ok :
    gf10R3C0P140.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((61/64),(31/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P141 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P141_ok :
    gf10R3C0P141.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((31/32),(1/1)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K9 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 0 gf10R3C0P133 gf10R3C0P134) (.split 0 gf10R3C0P135 gf10R3C0P136)) (.split 0 gf10R3C0P137 gf10R3C0P138)) (.split 0 (.split 0 gf10R3C0P139 gf10R3C0P140) gf10R3C0P141))
theorem gf10R3C0K9_ok : gf10R3C0K9.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((rootG10.splitHi 0).splitHi 0).splitHi 0) := ⟨⟨⟨⟨gf10R3C0P133_ok,gf10R3C0P134_ok⟩,⟨gf10R3C0P135_ok,gf10R3C0P136_ok⟩⟩,⟨gf10R3C0P137_ok,gf10R3C0P138_ok⟩⟩,⟨⟨gf10R3C0P139_ok,gf10R3C0P140_ok⟩,gf10R3C0P141_ok⟩⟩
#print axioms gf10R3C0K9_ok
end HTTrees.SpectralCert
