module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C9P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C9P0_ok :
    gf11R3C9P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P1_ok :
    gf11R3C9P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P2_ok :
    gf11R3C9P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C9P3_ok :
    gf11R3C9P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P4_ok :
    gf11R3C9P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P5_ok :
    gf11R3C9P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P6_ok :
    gf11R3C9P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P7_ok :
    gf11R3C9P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P8_ok :
    gf11R3C9P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P9_ok :
    gf11R3C9P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P10_ok :
    gf11R3C9P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P11_ok :
    gf11R3C9P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P12_ok :
    gf11R3C9P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P13_ok :
    gf11R3C9P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P14_ok :
    gf11R3C9P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P15_ok :
    gf11R3C9P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P16_ok :
    gf11R3C9P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C9K0 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C9P0 (.split 0 gf11R3C9P1 gf11R3C9P2)) (.split 1 gf11R3C9P3 gf11R3C9P4)) (.split 0 (.split 1 gf11R3C9P5 gf11R3C9P6) gf11R3C9P7)) (.split 1 (.split 0 gf11R3C9P8 gf11R3C9P9) gf11R3C9P10)) (.split 0 (.split 1 (.split 0 gf11R3C9P11 gf11R3C9P12) (.split 0 gf11R3C9P13 gf11R3C9P14)) (.split 1 gf11R3C9P15 gf11R3C9P16)))
theorem gf11R3C9K0_ok : gf11R3C9K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (rootG11.splitLo 1) := ⟨⟨⟨⟨⟨gf11R3C9P0_ok,⟨gf11R3C9P1_ok,gf11R3C9P2_ok⟩⟩,⟨gf11R3C9P3_ok,gf11R3C9P4_ok⟩⟩,⟨⟨gf11R3C9P5_ok,gf11R3C9P6_ok⟩,gf11R3C9P7_ok⟩⟩,⟨⟨gf11R3C9P8_ok,gf11R3C9P9_ok⟩,gf11R3C9P10_ok⟩⟩,⟨⟨⟨gf11R3C9P11_ok,gf11R3C9P12_ok⟩,⟨gf11R3C9P13_ok,gf11R3C9P14_ok⟩⟩,⟨gf11R3C9P15_ok,gf11R3C9P16_ok⟩⟩⟩
#print axioms gf11R3C9K0_ok
end HTTrees.SpectralCert
