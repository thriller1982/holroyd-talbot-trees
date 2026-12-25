module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P0_ok :
    gf11R0C8P0.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P1_ok :
    gf11R0C8P1.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P2_ok :
    gf11R0C8P2.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P3_ok :
    gf11R0C8P3.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P4 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P4_ok :
    gf11R0C8P4.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P5_ok :
    gf11R0C8P5.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P6 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P6_ok :
    gf11R0C8P6.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P7 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P7_ok :
    gf11R0C8P7.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P8_ok :
    gf11R0C8P8.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P9_ok :
    gf11R0C8P9.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P10_ok :
    gf11R0C8P10.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P11_ok :
    gf11R0C8P11.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P12_ok :
    gf11R0C8P12.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P13_ok :
    gf11R0C8P13.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P14_ok :
    gf11R0C8P14.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P15_ok :
    gf11R0C8P15.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P16_ok :
    gf11R0C8P16.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P17_ok :
    gf11R0C8P17.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P18_ok :
    gf11R0C8P18.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P19_ok :
    gf11R0C8P19.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P20_ok :
    gf11R0C8P20.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P21_ok :
    gf11R0C8P21.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K0 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C8P0 (.split 1 gf11R0C8P1 (.split 0 (.split 1 gf11R0C8P2 gf11R0C8P3) (.split 1 gf11R0C8P4 gf11R0C8P5)))) (.split 1 gf11R0C8P6 (.split 1 (.split 0 gf11R0C8P7 gf11R0C8P8) (.split 0 gf11R0C8P9 gf11R0C8P10)))) (.split 0 (.split 1 (.split 1 (.split 0 gf11R0C8P11 gf11R0C8P12) (.split 0 gf11R0C8P13 gf11R0C8P14)) (.split 1 gf11R0C8P15 gf11R0C8P16)) (.split 1 (.split 1 (.split 0 gf11R0C8P17 gf11R0C8P18) gf11R0C8P19) (.split 1 gf11R0C8P20 gf11R0C8P21))))
theorem gf11R0C8K0_ok : gf11R0C8K0.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitLo 0) := ⟨⟨⟨gf11R0C8P0_ok,⟨gf11R0C8P1_ok,⟨⟨gf11R0C8P2_ok,gf11R0C8P3_ok⟩,⟨gf11R0C8P4_ok,gf11R0C8P5_ok⟩⟩⟩⟩,⟨gf11R0C8P6_ok,⟨⟨gf11R0C8P7_ok,gf11R0C8P8_ok⟩,⟨gf11R0C8P9_ok,gf11R0C8P10_ok⟩⟩⟩⟩,⟨⟨⟨⟨gf11R0C8P11_ok,gf11R0C8P12_ok⟩,⟨gf11R0C8P13_ok,gf11R0C8P14_ok⟩⟩,⟨gf11R0C8P15_ok,gf11R0C8P16_ok⟩⟩,⟨⟨⟨gf11R0C8P17_ok,gf11R0C8P18_ok⟩,gf11R0C8P19_ok⟩,⟨gf11R0C8P20_ok,gf11R0C8P21_ok⟩⟩⟩⟩
#print axioms gf11R0C8K0_ok
end HTTrees.SpectralCert
