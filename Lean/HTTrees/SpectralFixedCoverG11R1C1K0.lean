module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C1P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C1P0_ok :
    gf11R1C1P0.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P1_ok :
    gf11R1C1P1.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C1P2_ok :
    gf11R1C1P2.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P3_ok :
    gf11R1C1P3.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P4_ok :
    gf11R1C1P4.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P5_ok :
    gf11R1C1P5.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P6_ok :
    gf11R1C1P6.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P7_ok :
    gf11R1C1P7.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P8 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C1P8_ok :
    gf11R1C1P8.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P9_ok :
    gf11R1C1P9.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P10_ok :
    gf11R1C1P10.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P11_ok :
    gf11R1C1P11.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P12_ok :
    gf11R1C1P12.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P13_ok :
    gf11R1C1P13.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P14_ok :
    gf11R1C1P14.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C1P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C1P15_ok :
    gf11R1C1P15.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C1K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R1C1P0 gf11R1C1P1) (.split 1 gf11R1C1P2 gf11R1C1P3)) (.split 0 (.split 1 gf11R1C1P4 gf11R1C1P5) (.split 1 gf11R1C1P6 gf11R1C1P7))) (.split 1 (.split 1 (.split 0 gf11R1C1P8 gf11R1C1P9) (.split 0 gf11R1C1P10 gf11R1C1P11)) (.split 1 (.split 0 gf11R1C1P12 gf11R1C1P13) (.split 0 gf11R1C1P14 gf11R1C1P15))))
theorem gf11R1C1K0_ok : gf11R1C1K0.valid (fun B w=>(gf11Checker (dualRow 1) (11/25) (131/200)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨⟨gf11R1C1P0_ok,gf11R1C1P1_ok⟩,⟨gf11R1C1P2_ok,gf11R1C1P3_ok⟩⟩,⟨⟨gf11R1C1P4_ok,gf11R1C1P5_ok⟩,⟨gf11R1C1P6_ok,gf11R1C1P7_ok⟩⟩⟩,⟨⟨⟨gf11R1C1P8_ok,gf11R1C1P9_ok⟩,⟨gf11R1C1P10_ok,gf11R1C1P11_ok⟩⟩,⟨⟨gf11R1C1P12_ok,gf11R1C1P13_ok⟩,⟨gf11R1C1P14_ok,gf11R1C1P15_ok⟩⟩⟩⟩
#print axioms gf11R1C1K0_ok
end HTTrees.SpectralCert
