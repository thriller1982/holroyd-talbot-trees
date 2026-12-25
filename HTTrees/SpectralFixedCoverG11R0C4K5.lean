module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P77_ok :
    gf11R0C4P77.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P78_ok :
    gf11R0C4P78.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P79_ok :
    gf11R0C4P79.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P80_ok :
    gf11R0C4P80.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P81_ok :
    gf11R0C4P81.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P82_ok :
    gf11R0C4P82.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(549/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P83_ok :
    gf11R0C4P83.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((549/160),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K5 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C4P77 gf11R0C4P78) (.split 1 gf11R0C4P79 gf11R0C4P80)) (.split 0 gf11R0C4P81 (.split 1 gf11R0C4P82 gf11R0C4P83)))
theorem gf11R0C4K5_ok : gf11R0C4K5.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := ⟨⟨⟨gf11R0C4P77_ok,gf11R0C4P78_ok⟩,⟨gf11R0C4P79_ok,gf11R0C4P80_ok⟩⟩,⟨gf11R0C4P81_ok,⟨gf11R0C4P82_ok,gf11R0C4P83_ok⟩⟩⟩
#print axioms gf11R0C4K5_ok
end HTTrees.SpectralCert
