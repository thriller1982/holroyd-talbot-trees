module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C11P71 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P71_ok :
    gf11R1C11P71.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P72_ok :
    gf11R1C11P72.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P73_ok :
    gf11R1C11P73.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P74_ok :
    gf11R1C11P74.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P75_ok :
    gf11R1C11P75.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P76_ok :
    gf11R1C11P76.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P77_ok :
    gf11R1C11P77.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P78_ok :
    gf11R1C11P78.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P79_ok :
    gf11R1C11P79.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P80_ok :
    gf11R1C11P80.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P81_ok :
    gf11R1C11P81.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P82_ok :
    gf11R1C11P82.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P83_ok :
    gf11R1C11P83.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P84_ok :
    gf11R1C11P84.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P85_ok :
    gf11R1C11P85.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P86_ok :
    gf11R1C11P86.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P87_ok :
    gf11R1C11P87.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C11P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C11P88_ok :
    gf11R1C11P88.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C11K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 gf11R1C11P71 gf11R1C11P72) (.split 1 gf11R1C11P73 gf11R1C11P74)) (.split 0 gf11R1C11P75 gf11R1C11P76)) (.split 1 gf11R1C11P77 gf11R1C11P78)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R1C11P79 gf11R1C11P80) (.split 1 gf11R1C11P81 gf11R1C11P82)) (.split 0 gf11R1C11P83 (.split 1 gf11R1C11P84 gf11R1C11P85))) (.split 1 (.split 0 gf11R1C11P86 gf11R1C11P87) gf11R1C11P88)))
theorem gf11R1C11K4_ok : gf11R1C11K4.valid (fun B w=>(gf11Checker (dualRow 1) (489/1000) (18/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R1C11P71_ok,gf11R1C11P72_ok⟩,⟨gf11R1C11P73_ok,gf11R1C11P74_ok⟩⟩,⟨gf11R1C11P75_ok,gf11R1C11P76_ok⟩⟩,⟨gf11R1C11P77_ok,gf11R1C11P78_ok⟩⟩,⟨⟨⟨⟨gf11R1C11P79_ok,gf11R1C11P80_ok⟩,⟨gf11R1C11P81_ok,gf11R1C11P82_ok⟩⟩,⟨gf11R1C11P83_ok,⟨gf11R1C11P84_ok,gf11R1C11P85_ok⟩⟩⟩,⟨⟨gf11R1C11P86_ok,gf11R1C11P87_ok⟩,gf11R1C11P88_ok⟩⟩⟩
#print axioms gf11R1C11K4_ok
end HTTrees.SpectralCert
