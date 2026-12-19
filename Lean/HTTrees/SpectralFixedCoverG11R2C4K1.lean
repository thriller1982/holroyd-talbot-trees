module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C4P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P13_ok :
    gf11R2C4P13.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P14_ok :
    gf11R2C4P14.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P15_ok :
    gf11R2C4P15.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P16_ok :
    gf11R2C4P16.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P17_ok :
    gf11R2C4P17.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P18_ok :
    gf11R2C4P18.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P19_ok :
    gf11R2C4P19.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P20_ok :
    gf11R2C4P20.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P21_ok :
    gf11R2C4P21.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P22_ok :
    gf11R2C4P22.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P23_ok :
    gf11R2C4P23.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P24_ok :
    gf11R2C4P24.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P25_ok :
    gf11R2C4P25.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P26_ok :
    gf11R2C4P26.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P27_ok :
    gf11R2C4P27.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P28_ok :
    gf11R2C4P28.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P29_ok :
    gf11R2C4P29.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P30_ok :
    gf11R2C4P30.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P31_ok :
    gf11R2C4P31.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P32_ok :
    gf11R2C4P32.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P33_ok :
    gf11R2C4P33.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P34_ok :
    gf11R2C4P34.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P35 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C4P35_ok :
    gf11R2C4P35.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C4K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R2C4P13 gf11R2C4P14) (.split 0 gf11R2C4P15 gf11R2C4P16)) (.split 1 (.split 0 gf11R2C4P17 gf11R2C4P18) (.split 0 gf11R2C4P19 (.split 0 gf11R2C4P20 gf11R2C4P21)))) (.split 0 (.split 0 (.split 1 gf11R2C4P22 gf11R2C4P23) (.split 1 gf11R2C4P24 gf11R2C4P25)) (.split 0 (.split 1 gf11R2C4P26 (.split 0 gf11R2C4P27 gf11R2C4P28)) (.split 1 (.split 0 gf11R2C4P29 (.split 1 gf11R2C4P30 gf11R2C4P31)) (.split 0 gf11R2C4P32 (.split 2 gf11R2C4P33 (.split 0 gf11R2C4P34 gf11R2C4P35)))))))
theorem gf11R2C4K1_ok : gf11R2C4K1.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R2C4P13_ok,gf11R2C4P14_ok⟩,⟨gf11R2C4P15_ok,gf11R2C4P16_ok⟩⟩,⟨⟨gf11R2C4P17_ok,gf11R2C4P18_ok⟩,⟨gf11R2C4P19_ok,⟨gf11R2C4P20_ok,gf11R2C4P21_ok⟩⟩⟩⟩,⟨⟨⟨gf11R2C4P22_ok,gf11R2C4P23_ok⟩,⟨gf11R2C4P24_ok,gf11R2C4P25_ok⟩⟩,⟨⟨gf11R2C4P26_ok,⟨gf11R2C4P27_ok,gf11R2C4P28_ok⟩⟩,⟨⟨gf11R2C4P29_ok,⟨gf11R2C4P30_ok,gf11R2C4P31_ok⟩⟩,⟨gf11R2C4P32_ok,⟨gf11R2C4P33_ok,⟨gf11R2C4P34_ok,gf11R2C4P35_ok⟩⟩⟩⟩⟩⟩⟩
#print axioms gf11R2C4K1_ok
end HTTrees.SpectralCert
