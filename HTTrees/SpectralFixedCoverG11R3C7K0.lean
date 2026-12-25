module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C7P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C7P0_ok :
    gf11R3C7P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P1_ok :
    gf11R3C7P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C7P2_ok :
    gf11R3C7P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P3_ok :
    gf11R3C7P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P4_ok :
    gf11R3C7P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P5_ok :
    gf11R3C7P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P6_ok :
    gf11R3C7P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P7_ok :
    gf11R3C7P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P8_ok :
    gf11R3C7P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P9_ok :
    gf11R3C7P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P10_ok :
    gf11R3C7P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P11_ok :
    gf11R3C7P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P12_ok :
    gf11R3C7P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P13_ok :
    gf11R3C7P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P14_ok :
    gf11R3C7P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P15_ok :
    gf11R3C7P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P16_ok :
    gf11R3C7P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P17_ok :
    gf11R3C7P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P18_ok :
    gf11R3C7P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P19_ok :
    gf11R3C7P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P20_ok :
    gf11R3C7P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P21_ok :
    gf11R3C7P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C7P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C7P22_ok :
    gf11R3C7P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C7K0 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C7P0 gf11R3C7P1) (.split 1 gf11R3C7P2 gf11R3C7P3)) (.split 0 gf11R3C7P4 gf11R3C7P5)) (.split 1 (.split 0 gf11R3C7P6 gf11R3C7P7) gf11R3C7P8)) (.split 0 (.split 1 (.split 0 gf11R3C7P9 gf11R3C7P10) (.split 0 gf11R3C7P11 gf11R3C7P12)) (.split 1 gf11R3C7P13 gf11R3C7P14))) (.split 1 (.split 0 (.split 1 gf11R3C7P15 gf11R3C7P16) (.split 1 gf11R3C7P17 gf11R3C7P18)) (.split 0 (.split 1 gf11R3C7P19 gf11R3C7P20) (.split 1 gf11R3C7P21 gf11R3C7P22))))
theorem gf11R3C7K0_ok : gf11R3C7K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (69/100)) B w=true) rootG11 := ⟨⟨⟨⟨⟨⟨gf11R3C7P0_ok,gf11R3C7P1_ok⟩,⟨gf11R3C7P2_ok,gf11R3C7P3_ok⟩⟩,⟨gf11R3C7P4_ok,gf11R3C7P5_ok⟩⟩,⟨⟨gf11R3C7P6_ok,gf11R3C7P7_ok⟩,gf11R3C7P8_ok⟩⟩,⟨⟨⟨gf11R3C7P9_ok,gf11R3C7P10_ok⟩,⟨gf11R3C7P11_ok,gf11R3C7P12_ok⟩⟩,⟨gf11R3C7P13_ok,gf11R3C7P14_ok⟩⟩⟩,⟨⟨⟨gf11R3C7P15_ok,gf11R3C7P16_ok⟩,⟨gf11R3C7P17_ok,gf11R3C7P18_ok⟩⟩,⟨⟨gf11R3C7P19_ok,gf11R3C7P20_ok⟩,⟨gf11R3C7P21_ok,gf11R3C7P22_ok⟩⟩⟩⟩
#print axioms gf11R3C7K0_ok
end HTTrees.SpectralCert
