module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P17 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P17_ok :
    gf10R3C0P17.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((1/4),(17/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P18 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P18_ok :
    gf10R3C0P18.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((1/4),(17/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P19 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P19_ok :
    gf10R3C0P19.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((1/4),(33/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P20 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P20_ok :
    gf10R3C0P20.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((33/128),(17/64)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P21 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P21_ok :
    gf10R3C0P21.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((17/64),(9/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P22 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P22_ok :
    gf10R3C0P22.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((17/64),(9/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P23 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P23_ok :
    gf10R3C0P23.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((17/64),(35/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P24 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P24_ok :
    gf10R3C0P24.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((35/128),(9/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P25 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P25_ok :
    gf10R3C0P25.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((9/32),(19/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P26 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P26_ok :
    gf10R3C0P26.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((9/32),(19/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P27 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P27_ok :
    gf10R3C0P27.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((19/64),(5/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P28 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P28_ok :
    gf10R3C0P28.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : ((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((5/16),(11/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P29 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P29_ok :
    gf10R3C0P29.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : ((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((11/32),(3/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K1 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R3C0P17 (.split 1 gf10R3C0P18 (.split 0 gf10R3C0P19 gf10R3C0P20))) (.split 1 gf10R3C0P21 (.split 1 gf10R3C0P22 (.split 0 gf10R3C0P23 gf10R3C0P24)))) (.split 0 (.split 1 gf10R3C0P25 gf10R3C0P26) gf10R3C0P27)) (.split 0 gf10R3C0P28 gf10R3C0P29))
theorem gf10R3C0K1_ok : gf10R3C0K1.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((rootG10.splitLo 0).splitHi 0).splitLo 0) := ⟨⟨⟨⟨gf10R3C0P17_ok,⟨gf10R3C0P18_ok,⟨gf10R3C0P19_ok,gf10R3C0P20_ok⟩⟩⟩,⟨gf10R3C0P21_ok,⟨gf10R3C0P22_ok,⟨gf10R3C0P23_ok,gf10R3C0P24_ok⟩⟩⟩⟩,⟨⟨gf10R3C0P25_ok,gf10R3C0P26_ok⟩,gf10R3C0P27_ok⟩⟩,⟨gf10R3C0P28_ok,gf10R3C0P29_ok⟩⟩
#print axioms gf10R3C0K1_ok
end HTTrees.SpectralCert
