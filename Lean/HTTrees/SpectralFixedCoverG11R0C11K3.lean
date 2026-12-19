module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C11P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P47_ok :
    gf11R0C11P47.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P48_ok :
    gf11R0C11P48.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P49_ok :
    gf11R0C11P49.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P50_ok :
    gf11R0C11P50.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P51_ok :
    gf11R0C11P51.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P52_ok :
    gf11R0C11P52.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P53_ok :
    gf11R0C11P53.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P54_ok :
    gf11R0C11P54.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P55_ok :
    gf11R0C11P55.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P56_ok :
    gf11R0C11P56.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P57_ok :
    gf11R0C11P57.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P58_ok :
    gf11R0C11P58.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P59_ok :
    gf11R0C11P59.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P60_ok :
    gf11R0C11P60.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P61_ok :
    gf11R0C11P61.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P62_ok :
    gf11R0C11P62.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P63_ok :
    gf11R0C11P63.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P64_ok :
    gf11R0C11P64.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P65_ok :
    gf11R0C11P65.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P66_ok :
    gf11R0C11P66.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P67_ok :
    gf11R0C11P67.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P68_ok :
    gf11R0C11P68.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P69_ok :
    gf11R0C11P69.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P70_ok :
    gf11R0C11P70.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C11K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 (.split 1 gf11R0C11P47 gf11R0C11P48) gf11R0C11P49) (.split 1 (.split 1 gf11R0C11P50 gf11R0C11P51) gf11R0C11P52)) (.split 0 (.split 1 gf11R0C11P53 gf11R0C11P54) (.split 1 gf11R0C11P55 gf11R0C11P56))) (.split 1 (.split 0 (.split 1 (.split 1 gf11R0C11P57 gf11R0C11P58) (.split 0 gf11R0C11P59 gf11R0C11P60)) (.split 1 (.split 0 gf11R0C11P61 gf11R0C11P62) (.split 0 gf11R0C11P63 gf11R0C11P64))) (.split 0 (.split 1 gf11R0C11P65 gf11R0C11P66) (.split 1 (.split 0 gf11R0C11P67 gf11R0C11P68) (.split 0 gf11R0C11P69 gf11R0C11P70)))))
theorem gf11R0C11K3_ok : gf11R0C11K3.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨⟨gf11R0C11P47_ok,gf11R0C11P48_ok⟩,gf11R0C11P49_ok⟩,⟨⟨gf11R0C11P50_ok,gf11R0C11P51_ok⟩,gf11R0C11P52_ok⟩⟩,⟨⟨gf11R0C11P53_ok,gf11R0C11P54_ok⟩,⟨gf11R0C11P55_ok,gf11R0C11P56_ok⟩⟩⟩,⟨⟨⟨⟨gf11R0C11P57_ok,gf11R0C11P58_ok⟩,⟨gf11R0C11P59_ok,gf11R0C11P60_ok⟩⟩,⟨⟨gf11R0C11P61_ok,gf11R0C11P62_ok⟩,⟨gf11R0C11P63_ok,gf11R0C11P64_ok⟩⟩⟩,⟨⟨gf11R0C11P65_ok,gf11R0C11P66_ok⟩,⟨⟨gf11R0C11P67_ok,gf11R0C11P68_ok⟩,⟨gf11R0C11P69_ok,gf11R0C11P70_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C11K3_ok
end HTTrees.SpectralCert
