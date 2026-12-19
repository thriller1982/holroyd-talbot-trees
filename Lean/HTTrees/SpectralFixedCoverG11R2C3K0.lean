module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C3P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C3P0_ok :
    gf11R2C3P0.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P1_ok :
    gf11R2C3P1.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P2_ok :
    gf11R2C3P2.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C3P3_ok :
    gf11R2C3P3.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P4_ok :
    gf11R2C3P4.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P5_ok :
    gf11R2C3P5.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P6_ok :
    gf11R2C3P6.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P7_ok :
    gf11R2C3P7.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P8_ok :
    gf11R2C3P8.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P9 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C3P9_ok :
    gf11R2C3P9.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P10_ok :
    gf11R2C3P10.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P11_ok :
    gf11R2C3P11.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P12_ok :
    gf11R2C3P12.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P13_ok :
    gf11R2C3P13.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P14_ok :
    gf11R2C3P14.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P15_ok :
    gf11R2C3P15.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C3P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C3P16_ok :
    gf11R2C3P16.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C3K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R2C3P0 (.split 0 gf11R2C3P1 gf11R2C3P2)) (.split 1 gf11R2C3P3 gf11R2C3P4)) (.split 0 (.split 1 gf11R2C3P5 gf11R2C3P6) (.split 1 gf11R2C3P7 gf11R2C3P8))) (.split 1 (.split 0 (.split 1 gf11R2C3P9 gf11R2C3P10) (.split 1 gf11R2C3P11 gf11R2C3P12)) (.split 0 (.split 1 gf11R2C3P13 gf11R2C3P14) (.split 1 gf11R2C3P15 gf11R2C3P16))))
theorem gf11R2C3K0_ok : gf11R2C3K0.valid (fun B w=>(gf11Checker (dualRow 2) (9/20) (133/200)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨⟨gf11R2C3P0_ok,⟨gf11R2C3P1_ok,gf11R2C3P2_ok⟩⟩,⟨gf11R2C3P3_ok,gf11R2C3P4_ok⟩⟩,⟨⟨gf11R2C3P5_ok,gf11R2C3P6_ok⟩,⟨gf11R2C3P7_ok,gf11R2C3P8_ok⟩⟩⟩,⟨⟨⟨gf11R2C3P9_ok,gf11R2C3P10_ok⟩,⟨gf11R2C3P11_ok,gf11R2C3P12_ok⟩⟩,⟨⟨gf11R2C3P13_ok,gf11R2C3P14_ok⟩,⟨gf11R2C3P15_ok,gf11R2C3P16_ok⟩⟩⟩⟩
#print axioms gf11R2C3K0_ok
end HTTrees.SpectralCert
