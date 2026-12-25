module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P131 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P131_ok :
    gf10R2C0P131.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/4),(97/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P132 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P132_ok :
    gf10R2C0P132.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/4),(193/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P133 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P133_ok :
    gf10R2C0P133.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((193/256),(97/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P134 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P134_ok :
    gf10R2C0P134.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((97/128),(49/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P135 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P135_ok :
    gf10R2C0P135.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((97/128),(49/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P136 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P136_ok :
    gf10R2C0P136.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((49/64),(99/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P137 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P137_ok :
    gf10R2C0P137.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((49/64),(99/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P138 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P138_ok :
    gf10R2C0P138.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((99/128),(25/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P139 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P139_ok :
    gf10R2C0P139.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((99/128),(25/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P140 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P140_ok :
    gf10R2C0P140.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((25/32),(101/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P141 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P141_ok :
    gf10R2C0P141.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((101/128),(51/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P142 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P142_ok :
    gf10R2C0P142.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((51/64),(103/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P143 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P143_ok :
    gf10R2C0P143.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((103/128),(13/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P144 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P144_ok :
    gf10R2C0P144.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((13/16),(105/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P145 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P145_ok :
    gf10R2C0P145.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((105/128),(53/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P146 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P146_ok :
    gf10R2C0P146.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((53/64),(27/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P147 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P147_ok :
    gf10R2C0P147.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((27/32),(55/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P148 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P148_ok :
    gf10R2C0P148.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((55/64),(7/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P149 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P149_ok :
    gf10R2C0P149.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((7/8),(57/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P150 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P150_ok :
    gf10R2C0P150.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((57/64),(29/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P151 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P151_ok :
    gf10R2C0P151.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((29/32),(15/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P152 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P152_ok :
    gf10R2C0P152.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((15/16),(31/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P153 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P153_ok :
    gf10R2C0P153.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((31/32),(1/1)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K8 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 1 gf10R2C0P131 (.split 0 gf10R2C0P132 gf10R2C0P133)) (.split 1 gf10R2C0P134 gf10R2C0P135)) (.split 0 (.split 1 gf10R2C0P136 gf10R2C0P137) (.split 1 gf10R2C0P138 gf10R2C0P139))) (.split 0 (.split 0 gf10R2C0P140 gf10R2C0P141) (.split 0 gf10R2C0P142 gf10R2C0P143))) (.split 0 (.split 0 (.split 0 gf10R2C0P144 gf10R2C0P145) gf10R2C0P146) (.split 0 gf10R2C0P147 gf10R2C0P148))) (.split 0 (.split 0 (.split 0 gf10R2C0P149 gf10R2C0P150) gf10R2C0P151) (.split 0 gf10R2C0P152 gf10R2C0P153)))
theorem gf10R2C0K8_ok : gf10R2C0K8.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((rootG10.splitHi 0).splitHi 0) := ⟨⟨⟨⟨⟨⟨gf10R2C0P131_ok,⟨gf10R2C0P132_ok,gf10R2C0P133_ok⟩⟩,⟨gf10R2C0P134_ok,gf10R2C0P135_ok⟩⟩,⟨⟨gf10R2C0P136_ok,gf10R2C0P137_ok⟩,⟨gf10R2C0P138_ok,gf10R2C0P139_ok⟩⟩⟩,⟨⟨gf10R2C0P140_ok,gf10R2C0P141_ok⟩,⟨gf10R2C0P142_ok,gf10R2C0P143_ok⟩⟩⟩,⟨⟨⟨gf10R2C0P144_ok,gf10R2C0P145_ok⟩,gf10R2C0P146_ok⟩,⟨gf10R2C0P147_ok,gf10R2C0P148_ok⟩⟩⟩,⟨⟨⟨gf10R2C0P149_ok,gf10R2C0P150_ok⟩,gf10R2C0P151_ok⟩,⟨gf10R2C0P152_ok,gf10R2C0P153_ok⟩⟩⟩
#print axioms gf10R2C0K8_ok
end HTTrees.SpectralCert
