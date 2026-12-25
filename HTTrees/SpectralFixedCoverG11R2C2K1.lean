module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C2P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P11_ok :
    gf11R2C2P11.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P12_ok :
    gf11R2C2P12.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P13_ok :
    gf11R2C2P13.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P14_ok :
    gf11R2C2P14.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P15_ok :
    gf11R2C2P15.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P16_ok :
    gf11R2C2P16.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P17_ok :
    gf11R2C2P17.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P18_ok :
    gf11R2C2P18.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P19_ok :
    gf11R2C2P19.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P20_ok :
    gf11R2C2P20.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P21_ok :
    gf11R2C2P21.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P22_ok :
    gf11R2C2P22.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P23_ok :
    gf11R2C2P23.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P24_ok :
    gf11R2C2P24.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P25_ok :
    gf11R2C2P25.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P26_ok :
    gf11R2C2P26.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P27_ok :
    gf11R2C2P27.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P28_ok :
    gf11R2C2P28.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P29_ok :
    gf11R2C2P29.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P30_ok :
    gf11R2C2P30.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P31_ok :
    gf11R2C2P31.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P32_ok :
    gf11R2C2P32.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C2K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R2C2P11 gf11R2C2P12) (.split 0 gf11R2C2P13 gf11R2C2P14)) (.split 1 (.split 0 gf11R2C2P15 gf11R2C2P16) (.split 0 gf11R2C2P17 (.split 0 gf11R2C2P18 gf11R2C2P19)))) (.split 0 (.split 0 (.split 1 gf11R2C2P20 gf11R2C2P21) (.split 1 gf11R2C2P22 gf11R2C2P23)) (.split 0 (.split 1 gf11R2C2P24 gf11R2C2P25) (.split 1 (.split 0 gf11R2C2P26 (.split 1 gf11R2C2P27 gf11R2C2P28)) (.split 0 gf11R2C2P29 (.split 2 gf11R2C2P30 (.split 1 gf11R2C2P31 gf11R2C2P32)))))))
theorem gf11R2C2K1_ok : gf11R2C2K1.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R2C2P11_ok,gf11R2C2P12_ok⟩,⟨gf11R2C2P13_ok,gf11R2C2P14_ok⟩⟩,⟨⟨gf11R2C2P15_ok,gf11R2C2P16_ok⟩,⟨gf11R2C2P17_ok,⟨gf11R2C2P18_ok,gf11R2C2P19_ok⟩⟩⟩⟩,⟨⟨⟨gf11R2C2P20_ok,gf11R2C2P21_ok⟩,⟨gf11R2C2P22_ok,gf11R2C2P23_ok⟩⟩,⟨⟨gf11R2C2P24_ok,gf11R2C2P25_ok⟩,⟨⟨gf11R2C2P26_ok,⟨gf11R2C2P27_ok,gf11R2C2P28_ok⟩⟩,⟨gf11R2C2P29_ok,⟨gf11R2C2P30_ok,⟨gf11R2C2P31_ok,gf11R2C2P32_ok⟩⟩⟩⟩⟩⟩⟩
#print axioms gf11R2C2K1_ok
end HTTrees.SpectralCert
