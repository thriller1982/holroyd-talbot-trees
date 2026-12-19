module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P88 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P88_ok :
    gf10R2C0P88.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((5/8),(81/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P89 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P89_ok :
    gf10R2C0P89.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((5/8),(81/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P90 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P90_ok :
    gf10R2C0P90.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((81/128),(41/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P91 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P91_ok :
    gf10R2C0P91.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((81/128),(41/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P92 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P92_ok :
    gf10R2C0P92.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((41/64),(83/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P93 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P93_ok :
    gf10R2C0P93.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((41/64),(83/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P94 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P94_ok :
    gf10R2C0P94.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((83/128),(21/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P95 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P95_ok :
    gf10R2C0P95.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((83/128),(21/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P96 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P96_ok :
    gf10R2C0P96.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((21/32),(85/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P97 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P97_ok :
    gf10R2C0P97.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((21/32),(85/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P98 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P98_ok :
    gf10R2C0P98.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((85/128),(43/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P99 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P99_ok :
    gf10R2C0P99.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((85/128),(171/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P100 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P100_ok :
    gf10R2C0P100.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((171/256),(43/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P101 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P101_ok :
    gf10R2C0P101.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((43/64),(87/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P102 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P102_ok :
    gf10R2C0P102.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((43/64),(173/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P103 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P103_ok :
    gf10R2C0P103.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((173/256),(87/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P104 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P104_ok :
    gf10R2C0P104.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((87/128),(11/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P105 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P105_ok :
    gf10R2C0P105.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((87/128),(175/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P106 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P106_ok :
    gf10R2C0P106.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((175/256),(11/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K6 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R2C0P88 gf10R2C0P89) (.split 1 gf10R2C0P90 gf10R2C0P91)) (.split 0 (.split 1 gf10R2C0P92 gf10R2C0P93) (.split 1 gf10R2C0P94 gf10R2C0P95))) (.split 0 (.split 0 (.split 1 gf10R2C0P96 gf10R2C0P97) (.split 1 gf10R2C0P98 (.split 0 gf10R2C0P99 gf10R2C0P100))) (.split 0 (.split 1 gf10R2C0P101 (.split 0 gf10R2C0P102 gf10R2C0P103)) (.split 1 gf10R2C0P104 (.split 0 gf10R2C0P105 gf10R2C0P106)))))
theorem gf10R2C0K6_ok : gf10R2C0K6.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0) := ⟨⟨⟨⟨gf10R2C0P88_ok,gf10R2C0P89_ok⟩,⟨gf10R2C0P90_ok,gf10R2C0P91_ok⟩⟩,⟨⟨gf10R2C0P92_ok,gf10R2C0P93_ok⟩,⟨gf10R2C0P94_ok,gf10R2C0P95_ok⟩⟩⟩,⟨⟨⟨gf10R2C0P96_ok,gf10R2C0P97_ok⟩,⟨gf10R2C0P98_ok,⟨gf10R2C0P99_ok,gf10R2C0P100_ok⟩⟩⟩,⟨⟨gf10R2C0P101_ok,⟨gf10R2C0P102_ok,gf10R2C0P103_ok⟩⟩,⟨gf10R2C0P104_ok,⟨gf10R2C0P105_ok,gf10R2C0P106_ok⟩⟩⟩⟩⟩
#print axioms gf10R2C0K6_ok
end HTTrees.SpectralCert
