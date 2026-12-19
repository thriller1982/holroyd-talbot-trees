module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P73_ok :
    gf11R0C8P73.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P74_ok :
    gf11R0C8P74.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P75_ok :
    gf11R0C8P75.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P76_ok :
    gf11R0C8P76.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P77_ok :
    gf11R0C8P77.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P78_ok :
    gf11R0C8P78.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P79_ok :
    gf11R0C8P79.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P80_ok :
    gf11R0C8P80.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(527/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P81_ok :
    gf11R0C8P81.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P82 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P82_ok :
    gf11R0C8P82.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P83_ok :
    gf11R0C8P83.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((527/160),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P84_ok :
    gf11R0C8P84.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P85 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P85_ok :
    gf11R0C8P85.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P86_ok :
    gf11R0C8P86.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(549/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P87_ok :
    gf11R0C8P87.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((549/160),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P88_ok :
    gf11R0C8P88.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P89 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P89_ok :
    gf11R0C8P89.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P90 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P90_ok :
    gf11R0C8P90.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P91 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P91_ok :
    gf11R0C8P91.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((549/160),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P92 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P92_ok :
    gf11R0C8P92.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R0C8P73 (.split 1 gf11R0C8P74 gf11R0C8P75)) (.split 0 gf11R0C8P76 gf11R0C8P77)) (.split 1 (.split 0 (.split 1 gf11R0C8P78 gf11R0C8P79) (.split 1 (.split 2 gf11R0C8P80 (.split 0 gf11R0C8P81 gf11R0C8P82)) (.split 2 gf11R0C8P83 (.split 0 gf11R0C8P84 gf11R0C8P85)))) (.split 0 (.split 1 gf11R0C8P86 gf11R0C8P87) (.split 1 (.split 2 gf11R0C8P88 (.split 0 gf11R0C8P89 gf11R0C8P90)) (.split 2 gf11R0C8P91 gf11R0C8P92)))))
theorem gf11R0C8K4_ok : gf11R0C8K4.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := ⟨⟨⟨gf11R0C8P73_ok,⟨gf11R0C8P74_ok,gf11R0C8P75_ok⟩⟩,⟨gf11R0C8P76_ok,gf11R0C8P77_ok⟩⟩,⟨⟨⟨gf11R0C8P78_ok,gf11R0C8P79_ok⟩,⟨⟨gf11R0C8P80_ok,⟨gf11R0C8P81_ok,gf11R0C8P82_ok⟩⟩,⟨gf11R0C8P83_ok,⟨gf11R0C8P84_ok,gf11R0C8P85_ok⟩⟩⟩⟩,⟨⟨gf11R0C8P86_ok,gf11R0C8P87_ok⟩,⟨⟨gf11R0C8P88_ok,⟨gf11R0C8P89_ok,gf11R0C8P90_ok⟩⟩,⟨gf11R0C8P91_ok,gf11R0C8P92_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C8K4_ok
end HTTrees.SpectralCert
