module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P75 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P75_ok :
    gf10R3C0P75.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((5/8),(81/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P76 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P76_ok :
    gf10R3C0P76.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((81/128),(41/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P77 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P77_ok :
    gf10R3C0P77.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((41/64),(83/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P78 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P78_ok :
    gf10R3C0P78.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((83/128),(21/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P79 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P79_ok :
    gf10R3C0P79.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((21/32),(85/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P80 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P80_ok :
    gf10R3C0P80.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((85/128),(43/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P81 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P81_ok :
    gf10R3C0P81.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((43/64),(87/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P82 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P82_ok :
    gf10R3C0P82.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((87/128),(11/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P83 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P83_ok :
    gf10R3C0P83.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((11/16),(89/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P84 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P84_ok :
    gf10R3C0P84.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((89/128),(45/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P85 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P85_ok :
    gf10R3C0P85.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((45/64),(91/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P86 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P86_ok :
    gf10R3C0P86.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((91/128),(23/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P87 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P87_ok :
    gf10R3C0P87.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((23/32),(93/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P88 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P88_ok :
    gf10R3C0P88.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((93/128),(47/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P89 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P89_ok :
    gf10R3C0P89.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((47/64),(95/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P90 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P90_ok :
    gf10R3C0P90.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((95/128),(3/4)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K6 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 0 gf10R3C0P75 gf10R3C0P76) (.split 0 gf10R3C0P77 gf10R3C0P78)) (.split 0 (.split 0 gf10R3C0P79 gf10R3C0P80) (.split 0 gf10R3C0P81 gf10R3C0P82))) (.split 0 (.split 0 (.split 0 gf10R3C0P83 gf10R3C0P84) (.split 0 gf10R3C0P85 gf10R3C0P86)) (.split 0 (.split 0 gf10R3C0P87 gf10R3C0P88) (.split 0 gf10R3C0P89 gf10R3C0P90))))
theorem gf10R3C0K6_ok : gf10R3C0K6.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((rootG10.splitHi 0).splitLo 0).splitHi 0) := ⟨⟨⟨⟨gf10R3C0P75_ok,gf10R3C0P76_ok⟩,⟨gf10R3C0P77_ok,gf10R3C0P78_ok⟩⟩,⟨⟨gf10R3C0P79_ok,gf10R3C0P80_ok⟩,⟨gf10R3C0P81_ok,gf10R3C0P82_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P83_ok,gf10R3C0P84_ok⟩,⟨gf10R3C0P85_ok,gf10R3C0P86_ok⟩⟩,⟨⟨gf10R3C0P87_ok,gf10R3C0P88_ok⟩,⟨gf10R3C0P89_ok,gf10R3C0P90_ok⟩⟩⟩⟩
#print axioms gf10R3C0K6_ok
end HTTrees.SpectralCert
