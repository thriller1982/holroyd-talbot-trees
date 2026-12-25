module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C6P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P69_ok :
    gf11R0C6P69.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P70_ok :
    gf11R0C6P70.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P71 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P71_ok :
    gf11R0C6P71.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P72_ok :
    gf11R0C6P72.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P73_ok :
    gf11R0C6P73.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P74_ok :
    gf11R0C6P74.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P75_ok :
    gf11R0C6P75.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P76_ok :
    gf11R0C6P76.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P77_ok :
    gf11R0C6P77.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P78_ok :
    gf11R0C6P78.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P79_ok :
    gf11R0C6P79.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P80_ok :
    gf11R0C6P80.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P81_ok :
    gf11R0C6P81.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P82_ok :
    gf11R0C6P82.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P83_ok :
    gf11R0C6P83.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P84_ok :
    gf11R0C6P84.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P85_ok :
    gf11R0C6P85.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P86_ok :
    gf11R0C6P86.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P87_ok :
    gf11R0C6P87.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P88_ok :
    gf11R0C6P88.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P89 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P89_ok :
    gf11R0C6P89.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P90 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P90_ok :
    gf11R0C6P90.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P91 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P91_ok :
    gf11R0C6P91.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P92 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P92_ok :
    gf11R0C6P92.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C6K5 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 gf11R0C6P69 gf11R0C6P70) (.split 1 gf11R0C6P71 gf11R0C6P72)) (.split 0 gf11R0C6P73 gf11R0C6P74)) (.split 1 gf11R0C6P75 gf11R0C6P76)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R0C6P77 gf11R0C6P78) (.split 1 (.split 0 gf11R0C6P79 (.split 1 gf11R0C6P80 gf11R0C6P81)) (.split 0 gf11R0C6P82 (.split 1 gf11R0C6P83 gf11R0C6P84)))) (.split 0 (.split 1 gf11R0C6P85 gf11R0C6P86) (.split 1 (.split 0 gf11R0C6P87 gf11R0C6P88) gf11R0C6P89))) (.split 1 (.split 0 gf11R0C6P90 gf11R0C6P91) gf11R0C6P92)))
theorem gf11R0C6K5_ok : gf11R0C6K5.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R0C6P69_ok,gf11R0C6P70_ok⟩,⟨gf11R0C6P71_ok,gf11R0C6P72_ok⟩⟩,⟨gf11R0C6P73_ok,gf11R0C6P74_ok⟩⟩,⟨gf11R0C6P75_ok,gf11R0C6P76_ok⟩⟩,⟨⟨⟨⟨gf11R0C6P77_ok,gf11R0C6P78_ok⟩,⟨⟨gf11R0C6P79_ok,⟨gf11R0C6P80_ok,gf11R0C6P81_ok⟩⟩,⟨gf11R0C6P82_ok,⟨gf11R0C6P83_ok,gf11R0C6P84_ok⟩⟩⟩⟩,⟨⟨gf11R0C6P85_ok,gf11R0C6P86_ok⟩,⟨⟨gf11R0C6P87_ok,gf11R0C6P88_ok⟩,gf11R0C6P89_ok⟩⟩⟩,⟨⟨gf11R0C6P90_ok,gf11R0C6P91_ok⟩,gf11R0C6P92_ok⟩⟩⟩
#print axioms gf11R0C6K5_ok
end HTTrees.SpectralCert
