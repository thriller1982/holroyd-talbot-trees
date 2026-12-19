module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C2P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P16_ok :
    gf11R0C2P16.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P17_ok :
    gf11R0C2P17.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P18_ok :
    gf11R0C2P18.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P19_ok :
    gf11R0C2P19.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P20_ok :
    gf11R0C2P20.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P21_ok :
    gf11R0C2P21.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P22_ok :
    gf11R0C2P22.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C2K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C2P16 gf11R0C2P17) (.split 1 gf11R0C2P18 gf11R0C2P19)) (.split 0 gf11R0C2P20 (.split 1 gf11R0C2P21 gf11R0C2P22)))
theorem gf11R0C2K1_ok : gf11R0C2K1.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨gf11R0C2P16_ok,gf11R0C2P17_ok⟩,⟨gf11R0C2P18_ok,gf11R0C2P19_ok⟩⟩,⟨gf11R0C2P20_ok,⟨gf11R0C2P21_ok,gf11R0C2P22_ok⟩⟩⟩
#print axioms gf11R0C2K1_ok
end HTTrees.SpectralCert
