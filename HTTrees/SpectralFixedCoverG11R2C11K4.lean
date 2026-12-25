module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C11P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P63_ok :
    gf11R2C11P63.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P64_ok :
    gf11R2C11P64.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P65_ok :
    gf11R2C11P65.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P66_ok :
    gf11R2C11P66.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P67_ok :
    gf11R2C11P67.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P68_ok :
    gf11R2C11P68.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P69_ok :
    gf11R2C11P69.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P70_ok :
    gf11R2C11P70.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P71 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P71_ok :
    gf11R2C11P71.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P72_ok :
    gf11R2C11P72.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P73_ok :
    gf11R2C11P73.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P74_ok :
    gf11R2C11P74.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P75_ok :
    gf11R2C11P75.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P76_ok :
    gf11R2C11P76.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P77_ok :
    gf11R2C11P77.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P78_ok :
    gf11R2C11P78.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P79_ok :
    gf11R2C11P79.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P80_ok :
    gf11R2C11P80.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P81_ok :
    gf11R2C11P81.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P82_ok :
    gf11R2C11P82.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C11K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 (.split 1 gf11R2C11P63 gf11R2C11P64) gf11R2C11P65) (.split 1 (.split 1 gf11R2C11P66 gf11R2C11P67) gf11R2C11P68)) (.split 1 (.split 0 gf11R2C11P69 gf11R2C11P70) gf11R2C11P71)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C11P72 gf11R2C11P73) (.split 1 gf11R2C11P74 gf11R2C11P75)) (.split 0 (.split 1 gf11R2C11P76 gf11R2C11P77) (.split 1 gf11R2C11P78 gf11R2C11P79))) (.split 1 (.split 0 gf11R2C11P80 gf11R2C11P81) gf11R2C11P82)))
theorem gf11R2C11K4_ok : gf11R2C11K4.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R2C11P63_ok,gf11R2C11P64_ok⟩,gf11R2C11P65_ok⟩,⟨⟨gf11R2C11P66_ok,gf11R2C11P67_ok⟩,gf11R2C11P68_ok⟩⟩,⟨⟨gf11R2C11P69_ok,gf11R2C11P70_ok⟩,gf11R2C11P71_ok⟩⟩,⟨⟨⟨⟨gf11R2C11P72_ok,gf11R2C11P73_ok⟩,⟨gf11R2C11P74_ok,gf11R2C11P75_ok⟩⟩,⟨⟨gf11R2C11P76_ok,gf11R2C11P77_ok⟩,⟨gf11R2C11P78_ok,gf11R2C11P79_ok⟩⟩⟩,⟨⟨gf11R2C11P80_ok,gf11R2C11P81_ok⟩,gf11R2C11P82_ok⟩⟩⟩
#print axioms gf11R2C11K4_ok
end HTTrees.SpectralCert
