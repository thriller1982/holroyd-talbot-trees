module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R0C0P156 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P156_ok :
    gf10R0C0P156.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/4),(97/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P157 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P157_ok :
    gf10R0C0P157.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/4),(193/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P158 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P158_ok :
    gf10R0C0P158.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((193/256),(97/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P159 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P159_ok :
    gf10R0C0P159.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((97/128),(49/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P160 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P160_ok :
    gf10R0C0P160.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((97/128),(195/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P161 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P161_ok :
    gf10R0C0P161.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((195/256),(49/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P162 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P162_ok :
    gf10R0C0P162.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((49/64),(99/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P163 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P163_ok :
    gf10R0C0P163.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((49/64),(197/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P164 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P164_ok :
    gf10R0C0P164.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((197/256),(99/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P165 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P165_ok :
    gf10R0C0P165.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((99/128),(25/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P166 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P166_ok :
    gf10R0C0P166.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((99/128),(25/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P167 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P167_ok :
    gf10R0C0P167.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((25/32),(101/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P168 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P168_ok :
    gf10R0C0P168.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((25/32),(101/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P169 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P169_ok :
    gf10R0C0P169.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((101/128),(51/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P170 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P170_ok :
    gf10R0C0P170.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((101/128),(51/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P171 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P171_ok :
    gf10R0C0P171.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((51/64),(103/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P172 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P172_ok :
    gf10R0C0P172.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((103/128),(13/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P173 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P173_ok :
    gf10R0C0P173.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((13/16),(105/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P174 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P174_ok :
    gf10R0C0P174.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((105/128),(53/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P175 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P175_ok :
    gf10R0C0P175.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((53/64),(27/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P176 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P176_ok :
    gf10R0C0P176.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((27/32),(55/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P177 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P177_ok :
    gf10R0C0P177.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((55/64),(7/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R0C0K9 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 0 (.split 1 gf10R0C0P156 (.split 0 gf10R0C0P157 gf10R0C0P158)) (.split 1 gf10R0C0P159 (.split 0 gf10R0C0P160 gf10R0C0P161))) (.split 0 (.split 1 gf10R0C0P162 (.split 0 gf10R0C0P163 gf10R0C0P164)) (.split 1 gf10R0C0P165 gf10R0C0P166))) (.split 0 (.split 0 (.split 1 gf10R0C0P167 gf10R0C0P168) (.split 1 gf10R0C0P169 gf10R0C0P170)) (.split 0 gf10R0C0P171 gf10R0C0P172))) (.split 0 (.split 0 (.split 0 gf10R0C0P173 gf10R0C0P174) gf10R0C0P175) (.split 0 gf10R0C0P176 gf10R0C0P177)))
theorem gf10R0C0K9_ok : gf10R0C0K9.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((rootG10.splitHi 0).splitHi 0).splitLo 0) := ⟨⟨⟨⟨⟨gf10R0C0P156_ok,⟨gf10R0C0P157_ok,gf10R0C0P158_ok⟩⟩,⟨gf10R0C0P159_ok,⟨gf10R0C0P160_ok,gf10R0C0P161_ok⟩⟩⟩,⟨⟨gf10R0C0P162_ok,⟨gf10R0C0P163_ok,gf10R0C0P164_ok⟩⟩,⟨gf10R0C0P165_ok,gf10R0C0P166_ok⟩⟩⟩,⟨⟨⟨gf10R0C0P167_ok,gf10R0C0P168_ok⟩,⟨gf10R0C0P169_ok,gf10R0C0P170_ok⟩⟩,⟨gf10R0C0P171_ok,gf10R0C0P172_ok⟩⟩⟩,⟨⟨⟨gf10R0C0P173_ok,gf10R0C0P174_ok⟩,gf10R0C0P175_ok⟩,⟨gf10R0C0P176_ok,gf10R0C0P177_ok⟩⟩⟩
#print axioms gf10R0C0K9_ok
end HTTrees.SpectralCert
