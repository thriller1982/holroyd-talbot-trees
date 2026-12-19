module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P0_ok :
    gf11R0C4P0.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P1_ok :
    gf11R0C4P1.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P2_ok :
    gf11R0C4P2.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P3_ok :
    gf11R0C4P3.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P4_ok :
    gf11R0C4P4.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P5_ok :
    gf11R0C4P5.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P6_ok :
    gf11R0C4P6.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P7_ok :
    gf11R0C4P7.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P8_ok :
    gf11R0C4P8.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P9_ok :
    gf11R0C4P9.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P10_ok :
    gf11R0C4P10.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P11_ok :
    gf11R0C4P11.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P12_ok :
    gf11R0C4P12.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P13_ok :
    gf11R0C4P13.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K0 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C4P0 (.split 1 gf11R0C4P1 gf11R0C4P2)) (.split 1 gf11R0C4P3 (.split 1 gf11R0C4P4 gf11R0C4P5))) (.split 0 (.split 1 (.split 1 gf11R0C4P6 gf11R0C4P7) (.split 1 gf11R0C4P8 gf11R0C4P9)) (.split 1 (.split 1 gf11R0C4P10 gf11R0C4P11) (.split 1 gf11R0C4P12 gf11R0C4P13))))
theorem gf11R0C4K0_ok : gf11R0C4K0.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitLo 0) := ⟨⟨⟨gf11R0C4P0_ok,⟨gf11R0C4P1_ok,gf11R0C4P2_ok⟩⟩,⟨gf11R0C4P3_ok,⟨gf11R0C4P4_ok,gf11R0C4P5_ok⟩⟩⟩,⟨⟨⟨gf11R0C4P6_ok,gf11R0C4P7_ok⟩,⟨gf11R0C4P8_ok,gf11R0C4P9_ok⟩⟩,⟨⟨gf11R0C4P10_ok,gf11R0C4P11_ok⟩,⟨gf11R0C4P12_ok,gf11R0C4P13_ok⟩⟩⟩⟩
#print axioms gf11R0C4K0_ok
end HTTrees.SpectralCert
