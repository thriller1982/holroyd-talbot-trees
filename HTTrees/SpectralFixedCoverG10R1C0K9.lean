module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P133 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P133_ok :
    gf10R1C0P133.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((11/16),(89/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P134 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P134_ok :
    gf10R1C0P134.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((11/16),(177/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P135 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P135_ok :
    gf10R1C0P135.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((177/256),(89/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P136 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P136_ok :
    gf10R1C0P136.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((89/128),(45/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P137 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P137_ok :
    gf10R1C0P137.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((89/128),(179/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P138 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P138_ok :
    gf10R1C0P138.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((179/256),(45/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P139 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P139_ok :
    gf10R1C0P139.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((45/64),(91/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P140 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P140_ok :
    gf10R1C0P140.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((45/64),(181/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P141 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P141_ok :
    gf10R1C0P141.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((181/256),(91/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P142 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P142_ok :
    gf10R1C0P142.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((91/128),(23/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P143 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P143_ok :
    gf10R1C0P143.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((91/128),(183/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P144 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P144_ok :
    gf10R1C0P144.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((183/256),(23/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P145 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P145_ok :
    gf10R1C0P145.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((23/32),(93/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P146 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P146_ok :
    gf10R1C0P146.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((23/32),(185/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P147 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P147_ok :
    gf10R1C0P147.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((185/256),(93/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P148 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P148_ok :
    gf10R1C0P148.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((93/128),(47/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P149 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P149_ok :
    gf10R1C0P149.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((93/128),(187/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P150 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P150_ok :
    gf10R1C0P150.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((187/256),(47/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P151 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P151_ok :
    gf10R1C0P151.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((47/64),(95/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P152 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P152_ok :
    gf10R1C0P152.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((47/64),(189/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P153 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P153_ok :
    gf10R1C0P153.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((189/256),(95/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P154 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P154_ok :
    gf10R1C0P154.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((95/128),(3/4)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P155 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P155_ok :
    gf10R1C0P155.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((95/128),(191/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P156 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P156_ok :
    gf10R1C0P156.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((191/256),(3/4)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K9 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R1C0P133 (.split 0 gf10R1C0P134 gf10R1C0P135)) (.split 1 gf10R1C0P136 (.split 0 gf10R1C0P137 gf10R1C0P138))) (.split 0 (.split 1 gf10R1C0P139 (.split 0 gf10R1C0P140 gf10R1C0P141)) (.split 1 gf10R1C0P142 (.split 0 gf10R1C0P143 gf10R1C0P144)))) (.split 0 (.split 0 (.split 1 gf10R1C0P145 (.split 0 gf10R1C0P146 gf10R1C0P147)) (.split 1 gf10R1C0P148 (.split 0 gf10R1C0P149 gf10R1C0P150))) (.split 0 (.split 1 gf10R1C0P151 (.split 0 gf10R1C0P152 gf10R1C0P153)) (.split 1 gf10R1C0P154 (.split 0 gf10R1C0P155 gf10R1C0P156)))))
theorem gf10R1C0K9_ok : gf10R1C0K9.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0) := ⟨⟨⟨⟨gf10R1C0P133_ok,⟨gf10R1C0P134_ok,gf10R1C0P135_ok⟩⟩,⟨gf10R1C0P136_ok,⟨gf10R1C0P137_ok,gf10R1C0P138_ok⟩⟩⟩,⟨⟨gf10R1C0P139_ok,⟨gf10R1C0P140_ok,gf10R1C0P141_ok⟩⟩,⟨gf10R1C0P142_ok,⟨gf10R1C0P143_ok,gf10R1C0P144_ok⟩⟩⟩⟩,⟨⟨⟨gf10R1C0P145_ok,⟨gf10R1C0P146_ok,gf10R1C0P147_ok⟩⟩,⟨gf10R1C0P148_ok,⟨gf10R1C0P149_ok,gf10R1C0P150_ok⟩⟩⟩,⟨⟨gf10R1C0P151_ok,⟨gf10R1C0P152_ok,gf10R1C0P153_ok⟩⟩,⟨gf10R1C0P154_ok,⟨gf10R1C0P155_ok,gf10R1C0P156_ok⟩⟩⟩⟩⟩
#print axioms gf10R1C0K9_ok
end HTTrees.SpectralCert
