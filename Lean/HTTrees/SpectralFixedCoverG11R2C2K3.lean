module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C2P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P55_ok :
    gf11R2C2P55.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P56_ok :
    gf11R2C2P56.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P57_ok :
    gf11R2C2P57.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P58_ok :
    gf11R2C2P58.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P59_ok :
    gf11R2C2P59.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P60_ok :
    gf11R2C2P60.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C2K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R2C2P55 gf11R2C2P56) (.split 1 (.split 0 gf11R2C2P57 (.split 1 gf11R2C2P58 gf11R2C2P59)) gf11R2C2P60))
theorem gf11R2C2K3_ok : gf11R2C2K3.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((rootG11.splitHi 1).splitHi 1) := ⟨⟨gf11R2C2P55_ok,gf11R2C2P56_ok⟩,⟨⟨gf11R2C2P57_ok,⟨gf11R2C2P58_ok,gf11R2C2P59_ok⟩⟩,gf11R2C2P60_ok⟩⟩
#print axioms gf11R2C2K3_ok
end HTTrees.SpectralCert
