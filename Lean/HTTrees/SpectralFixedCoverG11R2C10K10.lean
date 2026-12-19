module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P115 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P115_ok :
    gf11R2C10P115.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P116_ok :
    gf11R2C10P116.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P117 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P117_ok :
    gf11R2C10P117.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P118 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P118_ok :
    gf11R2C10P118.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P119 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P119_ok :
    gf11R2C10P119.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P120 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P120_ok :
    gf11R2C10P120.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P121 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P121_ok :
    gf11R2C10P121.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P122 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P122_ok :
    gf11R2C10P122.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P123 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P123_ok :
    gf11R2C10P123.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P124 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P124_ok :
    gf11R2C10P124.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P125 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P125_ok :
    gf11R2C10P125.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P126 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P126_ok :
    gf11R2C10P126.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P127 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P127_ok :
    gf11R2C10P127.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P128 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P128_ok :
    gf11R2C10P128.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P129 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P129_ok :
    gf11R2C10P129.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P130 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P130_ok :
    gf11R2C10P130.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P131 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P131_ok :
    gf11R2C10P131.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P132 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P132_ok :
    gf11R2C10P132.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P133 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P133_ok :
    gf11R2C10P133.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P134 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P134_ok :
    gf11R2C10P134.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P135 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P135_ok :
    gf11R2C10P135.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P136 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P136_ok :
    gf11R2C10P136.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P137 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P137_ok :
    gf11R2C10P137.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P138 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P138_ok :
    gf11R2C10P138.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K10 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R2C10P115 gf11R2C10P116) (.split 1 gf11R2C10P117 gf11R2C10P118)) (.split 0 (.split 1 gf11R2C10P119 gf11R2C10P120) (.split 1 gf11R2C10P121 gf11R2C10P122))) (.split 1 (.split 0 (.split 1 gf11R2C10P123 gf11R2C10P124) (.split 1 gf11R2C10P125 gf11R2C10P126)) (.split 0 (.split 1 gf11R2C10P127 gf11R2C10P128) (.split 1 gf11R2C10P129 gf11R2C10P130)))) (.split 0 (.split 1 (.split 0 gf11R2C10P131 gf11R2C10P132) (.split 0 gf11R2C10P133 gf11R2C10P134)) (.split 1 (.split 0 gf11R2C10P135 gf11R2C10P136) (.split 0 gf11R2C10P137 gf11R2C10P138))))
theorem gf11R2C10K10_ok : gf11R2C10K10.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨⟨⟨gf11R2C10P115_ok,gf11R2C10P116_ok⟩,⟨gf11R2C10P117_ok,gf11R2C10P118_ok⟩⟩,⟨⟨gf11R2C10P119_ok,gf11R2C10P120_ok⟩,⟨gf11R2C10P121_ok,gf11R2C10P122_ok⟩⟩⟩,⟨⟨⟨gf11R2C10P123_ok,gf11R2C10P124_ok⟩,⟨gf11R2C10P125_ok,gf11R2C10P126_ok⟩⟩,⟨⟨gf11R2C10P127_ok,gf11R2C10P128_ok⟩,⟨gf11R2C10P129_ok,gf11R2C10P130_ok⟩⟩⟩⟩,⟨⟨⟨gf11R2C10P131_ok,gf11R2C10P132_ok⟩,⟨gf11R2C10P133_ok,gf11R2C10P134_ok⟩⟩,⟨⟨gf11R2C10P135_ok,gf11R2C10P136_ok⟩,⟨gf11R2C10P137_ok,gf11R2C10P138_ok⟩⟩⟩⟩
#print axioms gf11R2C10K10_ok
end HTTrees.SpectralCert
