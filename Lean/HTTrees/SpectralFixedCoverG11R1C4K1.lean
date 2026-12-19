module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C4P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P17_ok :
    gf11R1C4P17.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P18_ok :
    gf11R1C4P18.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P19_ok :
    gf11R1C4P19.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P20_ok :
    gf11R1C4P20.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P21_ok :
    gf11R1C4P21.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P22_ok :
    gf11R1C4P22.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P23_ok :
    gf11R1C4P23.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P24_ok :
    gf11R1C4P24.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C4K1 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R1C4P17 gf11R1C4P18) (.split 0 gf11R1C4P19 gf11R1C4P20)) (.split 0 (.split 1 gf11R1C4P21 gf11R1C4P22) (.split 1 gf11R1C4P23 gf11R1C4P24)))
theorem gf11R1C4K1_ok : gf11R1C4K1.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨gf11R1C4P17_ok,gf11R1C4P18_ok⟩,⟨gf11R1C4P19_ok,gf11R1C4P20_ok⟩⟩,⟨⟨gf11R1C4P21_ok,gf11R1C4P22_ok⟩,⟨gf11R1C4P23_ok,gf11R1C4P24_ok⟩⟩⟩
#print axioms gf11R1C4K1_ok
end HTTrees.SpectralCert
