module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R0C0P47 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P47_ok :
    gf10R0C0P47.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((13/32),(53/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P48 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P48_ok :
    gf10R0C0P48.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((53/128),(27/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P49 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P49_ok :
    gf10R0C0P49.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((13/32),(53/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P50 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P50_ok :
    gf10R0C0P50.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((13/32),(53/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P51 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P51_ok :
    gf10R0C0P51.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((13/32),(53/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P52 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P52_ok :
    gf10R0C0P52.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((53/128),(27/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P53 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P53_ok :
    gf10R0C0P53.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((53/128),(27/64)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P54 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P54_ok :
    gf10R0C0P54.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((27/64),(7/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P55 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P55_ok :
    gf10R0C0P55.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((27/64),(55/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P56 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P56_ok :
    gf10R0C0P56.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((55/128),(7/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R0C0K3 : Cover (Fin 2) Bool := (.split 0 (.split 1 (.split 0 gf10R0C0P47 gf10R0C0P48) (.split 0 (.split 1 gf10R0C0P49 (.split 1 gf10R0C0P50 gf10R0C0P51)) (.split 1 gf10R0C0P52 gf10R0C0P53))) (.split 1 gf10R0C0P54 (.split 0 gf10R0C0P55 gf10R0C0P56)))
theorem gf10R0C0K3_ok : gf10R0C0K3.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := ⟨⟨⟨gf10R0C0P47_ok,gf10R0C0P48_ok⟩,⟨⟨gf10R0C0P49_ok,⟨gf10R0C0P50_ok,gf10R0C0P51_ok⟩⟩,⟨gf10R0C0P52_ok,gf10R0C0P53_ok⟩⟩⟩,⟨gf10R0C0P54_ok,⟨gf10R0C0P55_ok,gf10R0C0P56_ok⟩⟩⟩
#print axioms gf10R0C0K3_ok
end HTTrees.SpectralCert
