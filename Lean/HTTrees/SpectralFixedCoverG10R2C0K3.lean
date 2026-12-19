module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P39 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P39_ok :
    gf10R2C0P39.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/8),(25/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P40 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P40_ok :
    gf10R2C0P40.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((3/8),(25/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P41 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P41_ok :
    gf10R2C0P41.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((25/64),(13/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P42 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P42_ok :
    gf10R2C0P42.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((25/64),(13/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P43 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P43_ok :
    gf10R2C0P43.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((13/32),(27/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P44 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P44_ok :
    gf10R2C0P44.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((13/32),(27/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P45 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P45_ok :
    gf10R2C0P45.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((27/64),(7/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P46 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P46_ok :
    gf10R2C0P46.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((27/64),(55/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P47 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P47_ok :
    gf10R2C0P47.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((55/128),(7/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P48 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P48_ok :
    gf10R2C0P48.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((7/16),(29/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P49 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P49_ok :
    gf10R2C0P49.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((7/16),(57/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P50 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P50_ok :
    gf10R2C0P50.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((57/128),(29/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P51 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P51_ok :
    gf10R2C0P51.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((29/64),(15/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P52 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P52_ok :
    gf10R2C0P52.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((29/64),(59/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P53 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P53_ok :
    gf10R2C0P53.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((59/128),(15/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P54 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P54_ok :
    gf10R2C0P54.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((15/32),(31/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P55 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P55_ok :
    gf10R2C0P55.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((15/32),(61/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P56 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P56_ok :
    gf10R2C0P56.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((61/128),(31/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P57 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P57_ok :
    gf10R2C0P57.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((31/64),(1/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P58 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P58_ok :
    gf10R2C0P58.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((31/64),(63/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P59 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P59_ok :
    gf10R2C0P59.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((63/128),(1/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K3 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R2C0P39 gf10R2C0P40) (.split 1 gf10R2C0P41 gf10R2C0P42)) (.split 0 (.split 1 gf10R2C0P43 gf10R2C0P44) (.split 1 gf10R2C0P45 (.split 0 gf10R2C0P46 gf10R2C0P47)))) (.split 0 (.split 0 (.split 1 gf10R2C0P48 (.split 0 gf10R2C0P49 gf10R2C0P50)) (.split 1 gf10R2C0P51 (.split 0 gf10R2C0P52 gf10R2C0P53))) (.split 0 (.split 1 gf10R2C0P54 (.split 0 gf10R2C0P55 gf10R2C0P56)) (.split 1 gf10R2C0P57 (.split 0 gf10R2C0P58 gf10R2C0P59)))))
theorem gf10R2C0K3_ok : gf10R2C0K3.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((rootG10.splitLo 0).splitHi 0).splitHi 0) := ⟨⟨⟨⟨gf10R2C0P39_ok,gf10R2C0P40_ok⟩,⟨gf10R2C0P41_ok,gf10R2C0P42_ok⟩⟩,⟨⟨gf10R2C0P43_ok,gf10R2C0P44_ok⟩,⟨gf10R2C0P45_ok,⟨gf10R2C0P46_ok,gf10R2C0P47_ok⟩⟩⟩⟩,⟨⟨⟨gf10R2C0P48_ok,⟨gf10R2C0P49_ok,gf10R2C0P50_ok⟩⟩,⟨gf10R2C0P51_ok,⟨gf10R2C0P52_ok,gf10R2C0P53_ok⟩⟩⟩,⟨⟨gf10R2C0P54_ok,⟨gf10R2C0P55_ok,gf10R2C0P56_ok⟩⟩,⟨gf10R2C0P57_ok,⟨gf10R2C0P58_ok,gf10R2C0P59_ok⟩⟩⟩⟩⟩
#print axioms gf10R2C0K3_ok
end HTTrees.SpectralCert
