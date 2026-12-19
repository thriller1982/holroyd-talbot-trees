module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R2C0P107 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P107_ok :
    gf10R2C0P107.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((11/16),(89/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P108 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P108_ok :
    gf10R2C0P108.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((11/16),(177/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P109 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P109_ok :
    gf10R2C0P109.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((177/256),(89/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P110 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P110_ok :
    gf10R2C0P110.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((89/128),(45/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P111 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P111_ok :
    gf10R2C0P111.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((89/128),(179/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P112 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P112_ok :
    gf10R2C0P112.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((179/256),(45/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P113 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P113_ok :
    gf10R2C0P113.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((45/64),(91/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P114 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P114_ok :
    gf10R2C0P114.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((45/64),(181/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P115 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P115_ok :
    gf10R2C0P115.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((181/256),(91/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P116 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P116_ok :
    gf10R2C0P116.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((91/128),(23/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P117 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P117_ok :
    gf10R2C0P117.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((91/128),(183/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P118 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P118_ok :
    gf10R2C0P118.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((183/256),(23/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P119 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P119_ok :
    gf10R2C0P119.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((23/32),(93/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P120 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P120_ok :
    gf10R2C0P120.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((23/32),(185/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P121 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P121_ok :
    gf10R2C0P121.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((185/256),(93/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P122 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P122_ok :
    gf10R2C0P122.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((93/128),(47/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P123 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P123_ok :
    gf10R2C0P123.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((93/128),(187/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P124 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P124_ok :
    gf10R2C0P124.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((187/256),(47/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P125 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P125_ok :
    gf10R2C0P125.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((47/64),(95/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P126 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P126_ok :
    gf10R2C0P126.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((47/64),(189/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P127 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P127_ok :
    gf10R2C0P127.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((189/256),(95/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P128 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P128_ok :
    gf10R2C0P128.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) ((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((95/128),(3/4)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P129 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P129_ok :
    gf10R2C0P129.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((95/128),(191/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R2C0P130 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R2C0P130_ok :
    gf10R2C0P130.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 2)) (((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((191/256),(3/4)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R2C0K7 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R2C0P107 (.split 0 gf10R2C0P108 gf10R2C0P109)) (.split 1 gf10R2C0P110 (.split 0 gf10R2C0P111 gf10R2C0P112))) (.split 0 (.split 1 gf10R2C0P113 (.split 0 gf10R2C0P114 gf10R2C0P115)) (.split 1 gf10R2C0P116 (.split 0 gf10R2C0P117 gf10R2C0P118)))) (.split 0 (.split 0 (.split 1 gf10R2C0P119 (.split 0 gf10R2C0P120 gf10R2C0P121)) (.split 1 gf10R2C0P122 (.split 0 gf10R2C0P123 gf10R2C0P124))) (.split 0 (.split 1 gf10R2C0P125 (.split 0 gf10R2C0P126 gf10R2C0P127)) (.split 1 gf10R2C0P128 (.split 0 gf10R2C0P129 gf10R2C0P130)))))
theorem gf10R2C0K7_ok : gf10R2C0K7.valid (fun B w=>(gf10Checker (dualRow 2)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitHi 0).splitHi 0) := ⟨⟨⟨⟨gf10R2C0P107_ok,⟨gf10R2C0P108_ok,gf10R2C0P109_ok⟩⟩,⟨gf10R2C0P110_ok,⟨gf10R2C0P111_ok,gf10R2C0P112_ok⟩⟩⟩,⟨⟨gf10R2C0P113_ok,⟨gf10R2C0P114_ok,gf10R2C0P115_ok⟩⟩,⟨gf10R2C0P116_ok,⟨gf10R2C0P117_ok,gf10R2C0P118_ok⟩⟩⟩⟩,⟨⟨⟨gf10R2C0P119_ok,⟨gf10R2C0P120_ok,gf10R2C0P121_ok⟩⟩,⟨gf10R2C0P122_ok,⟨gf10R2C0P123_ok,gf10R2C0P124_ok⟩⟩⟩,⟨⟨gf10R2C0P125_ok,⟨gf10R2C0P126_ok,gf10R2C0P127_ok⟩⟩,⟨gf10R2C0P128_ok,⟨gf10R2C0P129_ok,gf10R2C0P130_ok⟩⟩⟩⟩⟩
#print axioms gf10R2C0K7_ok
end HTTrees.SpectralCert
