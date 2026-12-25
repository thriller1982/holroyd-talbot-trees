module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C1P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P13_ok :
    gf11R3C1P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P14_ok :
    gf11R3C1P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P15_ok :
    gf11R3C1P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P16_ok :
    gf11R3C1P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P17_ok :
    gf11R3C1P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P18_ok :
    gf11R3C1P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P19_ok :
    gf11R3C1P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P20_ok :
    gf11R3C1P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P21_ok :
    gf11R3C1P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P22_ok :
    gf11R3C1P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P23_ok :
    gf11R3C1P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P24_ok :
    gf11R3C1P24.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P25_ok :
    gf11R3C1P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C1K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R3C1P13 gf11R3C1P14) (.split 1 gf11R3C1P15 gf11R3C1P16)) (.split 1 (.split 0 gf11R3C1P17 gf11R3C1P18) (.split 0 gf11R3C1P19 gf11R3C1P20))) (.split 0 (.split 1 gf11R3C1P21 gf11R3C1P22) (.split 1 (.split 0 gf11R3C1P23 gf11R3C1P24) gf11R3C1P25)))
theorem gf11R3C1K1_ok : gf11R3C1K1.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R3C1P13_ok,gf11R3C1P14_ok⟩,⟨gf11R3C1P15_ok,gf11R3C1P16_ok⟩⟩,⟨⟨gf11R3C1P17_ok,gf11R3C1P18_ok⟩,⟨gf11R3C1P19_ok,gf11R3C1P20_ok⟩⟩⟩,⟨⟨gf11R3C1P21_ok,gf11R3C1P22_ok⟩,⟨⟨gf11R3C1P23_ok,gf11R3C1P24_ok⟩,gf11R3C1P25_ok⟩⟩⟩
#print axioms gf11R3C1K1_ok
end HTTrees.SpectralCert
