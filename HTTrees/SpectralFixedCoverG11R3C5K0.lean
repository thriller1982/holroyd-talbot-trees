module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C5P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C5P0_ok :
    gf11R3C5P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P1_ok :
    gf11R3C5P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P2_ok :
    gf11R3C5P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P3_ok :
    gf11R3C5P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P4_ok :
    gf11R3C5P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P5_ok :
    gf11R3C5P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P6_ok :
    gf11R3C5P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P7_ok :
    gf11R3C5P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P8_ok :
    gf11R3C5P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P9_ok :
    gf11R3C5P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P10_ok :
    gf11R3C5P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P11_ok :
    gf11R3C5P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P12_ok :
    gf11R3C5P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P13_ok :
    gf11R3C5P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P14_ok :
    gf11R3C5P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P15_ok :
    gf11R3C5P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P16_ok :
    gf11R3C5P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P17_ok :
    gf11R3C5P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P18_ok :
    gf11R3C5P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P19_ok :
    gf11R3C5P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P20_ok :
    gf11R3C5P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P21_ok :
    gf11R3C5P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P22_ok :
    gf11R3C5P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C5P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C5P23_ok :
    gf11R3C5P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (23/50) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C5K0 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C5P0 gf11R3C5P1) gf11R3C5P2) (.split 0 gf11R3C5P3 gf11R3C5P4)) (.split 1 gf11R3C5P5 gf11R3C5P6)) (.split 0 (.split 1 (.split 0 gf11R3C5P7 gf11R3C5P8) (.split 0 gf11R3C5P9 gf11R3C5P10)) (.split 1 gf11R3C5P11 gf11R3C5P12))) (.split 1 (.split 0 (.split 1 (.split 1 gf11R3C5P13 gf11R3C5P14) gf11R3C5P15) (.split 1 (.split 0 gf11R3C5P16 gf11R3C5P17) (.split 0 gf11R3C5P18 gf11R3C5P19))) (.split 0 (.split 1 gf11R3C5P20 gf11R3C5P21) (.split 1 gf11R3C5P22 gf11R3C5P23))))
theorem gf11R3C5K0_ok : gf11R3C5K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (23/50) (17/25)) B w=true) rootG11 := ⟨⟨⟨⟨⟨⟨gf11R3C5P0_ok,gf11R3C5P1_ok⟩,gf11R3C5P2_ok⟩,⟨gf11R3C5P3_ok,gf11R3C5P4_ok⟩⟩,⟨gf11R3C5P5_ok,gf11R3C5P6_ok⟩⟩,⟨⟨⟨gf11R3C5P7_ok,gf11R3C5P8_ok⟩,⟨gf11R3C5P9_ok,gf11R3C5P10_ok⟩⟩,⟨gf11R3C5P11_ok,gf11R3C5P12_ok⟩⟩⟩,⟨⟨⟨⟨gf11R3C5P13_ok,gf11R3C5P14_ok⟩,gf11R3C5P15_ok⟩,⟨⟨gf11R3C5P16_ok,gf11R3C5P17_ok⟩,⟨gf11R3C5P18_ok,gf11R3C5P19_ok⟩⟩⟩,⟨⟨gf11R3C5P20_ok,gf11R3C5P21_ok⟩,⟨gf11R3C5P22_ok,gf11R3C5P23_ok⟩⟩⟩⟩
#print axioms gf11R3C5K0_ok
end HTTrees.SpectralCert
