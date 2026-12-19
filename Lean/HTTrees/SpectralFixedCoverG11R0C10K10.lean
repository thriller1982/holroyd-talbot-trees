module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C10P155 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P155_ok :
    gf11R0C10P155.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P156 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P156_ok :
    gf11R0C10P156.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P157 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P157_ok :
    gf11R0C10P157.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P158 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P158_ok :
    gf11R0C10P158.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P159 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P159_ok :
    gf11R0C10P159.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P160 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P160_ok :
    gf11R0C10P160.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(549/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P161 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P161_ok :
    gf11R0C10P161.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((549/160),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C10K10 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C10P155 gf11R0C10P156) (.split 1 gf11R0C10P157 gf11R0C10P158)) (.split 0 gf11R0C10P159 (.split 1 gf11R0C10P160 gf11R0C10P161)))
theorem gf11R0C10K10_ok : gf11R0C10K10.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := ⟨⟨⟨gf11R0C10P155_ok,gf11R0C10P156_ok⟩,⟨gf11R0C10P157_ok,gf11R0C10P158_ok⟩⟩,⟨gf11R0C10P159_ok,⟨gf11R0C10P160_ok,gf11R0C10P161_ok⟩⟩⟩
#print axioms gf11R0C10K10_ok
end HTTrees.SpectralCert
