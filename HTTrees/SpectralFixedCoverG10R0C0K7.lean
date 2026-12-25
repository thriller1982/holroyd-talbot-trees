module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R0C0P109 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P109_ok :
    gf10R0C0P109.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((5/8),(81/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P110 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P110_ok :
    gf10R0C0P110.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((5/8),(81/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P111 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P111_ok :
    gf10R0C0P111.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((81/128),(41/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P112 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P112_ok :
    gf10R0C0P112.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((81/128),(41/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P113 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P113_ok :
    gf10R0C0P113.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((81/128),(41/64)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P114 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P114_ok :
    gf10R0C0P114.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((41/64),(83/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P115 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P115_ok :
    gf10R0C0P115.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((41/64),(83/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P116 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P116_ok :
    gf10R0C0P116.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((41/64),(83/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P117 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P117_ok :
    gf10R0C0P117.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((83/128),(21/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P118 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P118_ok :
    gf10R0C0P118.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((83/128),(21/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P119 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P119_ok :
    gf10R0C0P119.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((83/128),(21/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P120 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P120_ok :
    gf10R0C0P120.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((21/32),(85/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P121 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P121_ok :
    gf10R0C0P121.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((21/32),(85/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P122 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P122_ok :
    gf10R0C0P122.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((21/32),(85/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P123 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P123_ok :
    gf10R0C0P123.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((85/128),(43/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P124 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P124_ok :
    gf10R0C0P124.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((85/128),(171/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P125 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P125_ok :
    gf10R0C0P125.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((171/256),(43/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P126 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P126_ok :
    gf10R0C0P126.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((43/64),(87/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P127 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P127_ok :
    gf10R0C0P127.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((43/64),(173/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P128 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P128_ok :
    gf10R0C0P128.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((173/256),(87/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P129 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P129_ok :
    gf10R0C0P129.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((87/128),(11/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P130 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P130_ok :
    gf10R0C0P130.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((87/128),(175/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P131 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P131_ok :
    gf10R0C0P131.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((175/256),(11/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R0C0K7 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R0C0P109 gf10R0C0P110) (.split 1 gf10R0C0P111 (.split 1 gf10R0C0P112 gf10R0C0P113))) (.split 0 (.split 1 gf10R0C0P114 (.split 1 gf10R0C0P115 gf10R0C0P116)) (.split 1 gf10R0C0P117 (.split 1 gf10R0C0P118 gf10R0C0P119)))) (.split 0 (.split 0 (.split 1 gf10R0C0P120 (.split 1 gf10R0C0P121 gf10R0C0P122)) (.split 1 gf10R0C0P123 (.split 0 gf10R0C0P124 gf10R0C0P125))) (.split 0 (.split 1 gf10R0C0P126 (.split 0 gf10R0C0P127 gf10R0C0P128)) (.split 1 gf10R0C0P129 (.split 0 gf10R0C0P130 gf10R0C0P131)))))
theorem gf10R0C0K7_ok : gf10R0C0K7.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitLo 0) := ⟨⟨⟨⟨gf10R0C0P109_ok,gf10R0C0P110_ok⟩,⟨gf10R0C0P111_ok,⟨gf10R0C0P112_ok,gf10R0C0P113_ok⟩⟩⟩,⟨⟨gf10R0C0P114_ok,⟨gf10R0C0P115_ok,gf10R0C0P116_ok⟩⟩,⟨gf10R0C0P117_ok,⟨gf10R0C0P118_ok,gf10R0C0P119_ok⟩⟩⟩⟩,⟨⟨⟨gf10R0C0P120_ok,⟨gf10R0C0P121_ok,gf10R0C0P122_ok⟩⟩,⟨gf10R0C0P123_ok,⟨gf10R0C0P124_ok,gf10R0C0P125_ok⟩⟩⟩,⟨⟨gf10R0C0P126_ok,⟨gf10R0C0P127_ok,gf10R0C0P128_ok⟩⟩,⟨gf10R0C0P129_ok,⟨gf10R0C0P130_ok,gf10R0C0P131_ok⟩⟩⟩⟩⟩
#print axioms gf10R0C0K7_ok
end HTTrees.SpectralCert
