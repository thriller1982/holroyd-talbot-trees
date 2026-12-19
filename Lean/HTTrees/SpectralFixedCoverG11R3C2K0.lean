module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C2P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C2P0_ok :
    gf11R3C2P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P1_ok :
    gf11R3C2P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P2_ok :
    gf11R3C2P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P3_ok :
    gf11R3C2P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P4_ok :
    gf11R3C2P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P5_ok :
    gf11R3C2P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P6_ok :
    gf11R3C2P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P7_ok :
    gf11R3C2P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P8_ok :
    gf11R3C2P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P9_ok :
    gf11R3C2P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P10_ok :
    gf11R3C2P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P11_ok :
    gf11R3C2P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P12_ok :
    gf11R3C2P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P13_ok :
    gf11R3C2P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P14_ok :
    gf11R3C2P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P15_ok :
    gf11R3C2P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P16_ok :
    gf11R3C2P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P17_ok :
    gf11R3C2P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P18_ok :
    gf11R3C2P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P19_ok :
    gf11R3C2P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P20_ok :
    gf11R3C2P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P21_ok :
    gf11R3C2P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P22_ok :
    gf11R3C2P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P23_ok :
    gf11R3C2P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C2K0 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 0 (.split 1 gf11R3C2P0 gf11R3C2P1) gf11R3C2P2) (.split 1 gf11R3C2P3 gf11R3C2P4)) (.split 0 (.split 0 (.split 1 gf11R3C2P5 gf11R3C2P6) gf11R3C2P7) (.split 1 gf11R3C2P8 gf11R3C2P9))) (.split 1 (.split 0 (.split 1 (.split 0 gf11R3C2P10 gf11R3C2P11) (.split 0 gf11R3C2P12 gf11R3C2P13)) (.split 1 gf11R3C2P14 gf11R3C2P15)) (.split 0 (.split 0 (.split 1 gf11R3C2P16 gf11R3C2P17) (.split 1 gf11R3C2P18 gf11R3C2P19)) (.split 1 (.split 0 gf11R3C2P20 gf11R3C2P21) (.split 0 gf11R3C2P22 gf11R3C2P23)))))
theorem gf11R3C2K0_ok : gf11R3C2K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (rootG11.splitLo 1) := ⟨⟨⟨⟨⟨gf11R3C2P0_ok,gf11R3C2P1_ok⟩,gf11R3C2P2_ok⟩,⟨gf11R3C2P3_ok,gf11R3C2P4_ok⟩⟩,⟨⟨⟨gf11R3C2P5_ok,gf11R3C2P6_ok⟩,gf11R3C2P7_ok⟩,⟨gf11R3C2P8_ok,gf11R3C2P9_ok⟩⟩⟩,⟨⟨⟨⟨gf11R3C2P10_ok,gf11R3C2P11_ok⟩,⟨gf11R3C2P12_ok,gf11R3C2P13_ok⟩⟩,⟨gf11R3C2P14_ok,gf11R3C2P15_ok⟩⟩,⟨⟨⟨gf11R3C2P16_ok,gf11R3C2P17_ok⟩,⟨gf11R3C2P18_ok,gf11R3C2P19_ok⟩⟩,⟨⟨gf11R3C2P20_ok,gf11R3C2P21_ok⟩,⟨gf11R3C2P22_ok,gf11R3C2P23_ok⟩⟩⟩⟩⟩
#print axioms gf11R3C2K0_ok
end HTTrees.SpectralCert
