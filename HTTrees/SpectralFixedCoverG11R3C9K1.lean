module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C9P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P17_ok :
    gf11R3C9P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P18_ok :
    gf11R3C9P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P19_ok :
    gf11R3C9P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P20_ok :
    gf11R3C9P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P21_ok :
    gf11R3C9P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P22_ok :
    gf11R3C9P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P23_ok :
    gf11R3C9P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P24_ok :
    gf11R3C9P24.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C9P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C9P25_ok :
    gf11R3C9P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C9K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R3C9P17 gf11R3C9P18) gf11R3C9P19) (.split 1 gf11R3C9P20 gf11R3C9P21)) (.split 0 (.split 1 gf11R3C9P22 gf11R3C9P23) (.split 1 gf11R3C9P24 gf11R3C9P25)))
theorem gf11R3C9K1_ok : gf11R3C9K1.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (141/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R3C9P17_ok,gf11R3C9P18_ok⟩,gf11R3C9P19_ok⟩,⟨gf11R3C9P20_ok,gf11R3C9P21_ok⟩⟩,⟨⟨gf11R3C9P22_ok,gf11R3C9P23_ok⟩,⟨gf11R3C9P24_ok,gf11R3C9P25_ok⟩⟩⟩
#print axioms gf11R3C9K1_ok
end HTTrees.SpectralCert
