module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C11P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P0_ok :
    gf11R1C11P0.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P1_ok :
    gf11R1C11P1.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P2_ok :
    gf11R1C11P2.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P3_ok :
    gf11R1C11P3.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(290883/800000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P4_ok :
    gf11R1C11P4.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P5 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P5_ok :
    gf11R1C11P5.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P6 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P6_ok :
    gf11R1C11P6.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P7_ok :
    gf11R1C11P7.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P8 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P8_ok :
    gf11R1C11P8.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P9 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P9_ok :
    gf11R1C11P9.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P10_ok :
    gf11R1C11P10.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P11_ok :
    gf11R1C11P11.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P12 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C11P12_ok :
    gf11R1C11P12.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(823/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P13_ok :
    gf11R1C11P13.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((823/320),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P14_ok :
    gf11R1C11P14.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C11K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R1C11P0 (.split 0 (.split 1 gf11R1C11P1 (.split 1 gf11R1C11P2 (.split 0 gf11R1C11P3 gf11R1C11P4))) (.split 1 gf11R1C11P5 (.split 1 gf11R1C11P6 gf11R1C11P7)))) (.split 1 gf11R1C11P8 (.split 0 (.split 1 gf11R1C11P9 (.split 1 gf11R1C11P10 gf11R1C11P11)) (.split 1 (.split 1 gf11R1C11P12 gf11R1C11P13) gf11R1C11P14))))
theorem gf11R1C11K0_ok : gf11R1C11K0.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1) := ⟨⟨gf11R1C11P0_ok,⟨⟨gf11R1C11P1_ok,⟨gf11R1C11P2_ok,⟨gf11R1C11P3_ok,gf11R1C11P4_ok⟩⟩⟩,⟨gf11R1C11P5_ok,⟨gf11R1C11P6_ok,gf11R1C11P7_ok⟩⟩⟩⟩,⟨gf11R1C11P8_ok,⟨⟨gf11R1C11P9_ok,⟨gf11R1C11P10_ok,gf11R1C11P11_ok⟩⟩,⟨⟨gf11R1C11P12_ok,gf11R1C11P13_ok⟩,gf11R1C11P14_ok⟩⟩⟩⟩
#print axioms gf11R1C11K0_ok
end HTTrees.SpectralCert
