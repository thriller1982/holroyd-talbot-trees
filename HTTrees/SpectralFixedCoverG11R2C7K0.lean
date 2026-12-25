module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C7P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C7P0_ok :
    gf11R2C7P0.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C7P1_ok :
    gf11R2C7P1.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P2_ok :
    gf11R2C7P2.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C7P3_ok :
    gf11R2C7P3.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P4_ok :
    gf11R2C7P4.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P5 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C7P5_ok :
    gf11R2C7P5.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P6_ok :
    gf11R2C7P6.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P7_ok :
    gf11R2C7P7.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P8_ok :
    gf11R2C7P8.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P9_ok :
    gf11R2C7P9.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P10_ok :
    gf11R2C7P10.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P11_ok :
    gf11R2C7P11.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P12_ok :
    gf11R2C7P12.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P13 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C7P13_ok :
    gf11R2C7P13.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P14_ok :
    gf11R2C7P14.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P15_ok :
    gf11R2C7P15.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P16_ok :
    gf11R2C7P16.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P17_ok :
    gf11R2C7P17.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P18_ok :
    gf11R2C7P18.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P19_ok :
    gf11R2C7P19.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C7P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C7P20_ok :
    gf11R2C7P20.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (47/100) (69/100)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C7K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R2C7P0 (.split 0 (.split 1 gf11R2C7P1 gf11R2C7P2) (.split 1 gf11R2C7P3 gf11R2C7P4))) (.split 1 gf11R2C7P5 (.split 0 gf11R2C7P6 gf11R2C7P7))) (.split 0 (.split 1 (.split 0 gf11R2C7P8 gf11R2C7P9) gf11R2C7P10) (.split 1 gf11R2C7P11 gf11R2C7P12))) (.split 1 (.split 0 (.split 1 gf11R2C7P13 gf11R2C7P14) (.split 1 gf11R2C7P15 gf11R2C7P16)) (.split 0 (.split 1 gf11R2C7P17 gf11R2C7P18) (.split 1 gf11R2C7P19 gf11R2C7P20))))
theorem gf11R2C7K0_ok : gf11R2C7K0.valid (fun B w=>(gf11Checker (dualRow 2) (47/100) (69/100)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨⟨gf11R2C7P0_ok,⟨⟨gf11R2C7P1_ok,gf11R2C7P2_ok⟩,⟨gf11R2C7P3_ok,gf11R2C7P4_ok⟩⟩⟩,⟨gf11R2C7P5_ok,⟨gf11R2C7P6_ok,gf11R2C7P7_ok⟩⟩⟩,⟨⟨⟨gf11R2C7P8_ok,gf11R2C7P9_ok⟩,gf11R2C7P10_ok⟩,⟨gf11R2C7P11_ok,gf11R2C7P12_ok⟩⟩⟩,⟨⟨⟨gf11R2C7P13_ok,gf11R2C7P14_ok⟩,⟨gf11R2C7P15_ok,gf11R2C7P16_ok⟩⟩,⟨⟨gf11R2C7P17_ok,gf11R2C7P18_ok⟩,⟨gf11R2C7P19_ok,gf11R2C7P20_ok⟩⟩⟩⟩
#print axioms gf11R2C7K0_ok
end HTTrees.SpectralCert
