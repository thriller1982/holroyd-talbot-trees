module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P145 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P145_ok :
    gf11R0C4P145.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P146 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P146_ok :
    gf11R0C4P146.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P147 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P147_ok :
    gf11R0C4P147.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P148 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P148_ok :
    gf11R0C4P148.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K10 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R0C4P145 (.split 1 gf11R0C4P146 gf11R0C4P147)) gf11R0C4P148)
theorem gf11R0C4K10_ok : gf11R0C4K10.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((rootG11.splitHi 1).splitHi 0).splitHi 1) := ⟨⟨gf11R0C4P145_ok,⟨gf11R0C4P146_ok,gf11R0C4P147_ok⟩⟩,gf11R0C4P148_ok⟩
#print axioms gf11R0C4K10_ok
end HTTrees.SpectralCert
