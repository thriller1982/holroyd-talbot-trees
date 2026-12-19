module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C5P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C5P0_ok :
    gf11R1C5P0.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C5P1_ok :
    gf11R1C5P1.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P2_ok :
    gf11R1C5P2.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C5P3_ok :
    gf11R1C5P3.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P4_ok :
    gf11R1C5P4.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P5_ok :
    gf11R1C5P5.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P6_ok :
    gf11R1C5P6.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P7_ok :
    gf11R1C5P7.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P8_ok :
    gf11R1C5P8.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P9_ok :
    gf11R1C5P9.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P10_ok :
    gf11R1C5P10.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P11 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C5P11_ok :
    gf11R1C5P11.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P12_ok :
    gf11R1C5P12.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P13_ok :
    gf11R1C5P13.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P14_ok :
    gf11R1C5P14.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P15_ok :
    gf11R1C5P15.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P16_ok :
    gf11R1C5P16.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P17_ok :
    gf11R1C5P17.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P18_ok :
    gf11R1C5P18.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C5K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R1C5P0 (.split 1 gf11R1C5P1 gf11R1C5P2)) (.split 1 gf11R1C5P3 (.split 1 gf11R1C5P4 gf11R1C5P5))) (.split 0 (.split 1 (.split 1 gf11R1C5P6 gf11R1C5P7) gf11R1C5P8) (.split 1 gf11R1C5P9 gf11R1C5P10))) (.split 1 (.split 1 (.split 0 gf11R1C5P11 gf11R1C5P12) (.split 0 gf11R1C5P13 gf11R1C5P14)) (.split 1 (.split 0 gf11R1C5P15 gf11R1C5P16) (.split 0 gf11R1C5P17 gf11R1C5P18))))
theorem gf11R1C5K0_ok : gf11R1C5K0.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨⟨gf11R1C5P0_ok,⟨gf11R1C5P1_ok,gf11R1C5P2_ok⟩⟩,⟨gf11R1C5P3_ok,⟨gf11R1C5P4_ok,gf11R1C5P5_ok⟩⟩⟩,⟨⟨⟨gf11R1C5P6_ok,gf11R1C5P7_ok⟩,gf11R1C5P8_ok⟩,⟨gf11R1C5P9_ok,gf11R1C5P10_ok⟩⟩⟩,⟨⟨⟨gf11R1C5P11_ok,gf11R1C5P12_ok⟩,⟨gf11R1C5P13_ok,gf11R1C5P14_ok⟩⟩,⟨⟨gf11R1C5P15_ok,gf11R1C5P16_ok⟩,⟨gf11R1C5P17_ok,gf11R1C5P18_ok⟩⟩⟩⟩
#print axioms gf11R1C5K0_ok
end HTTrees.SpectralCert
