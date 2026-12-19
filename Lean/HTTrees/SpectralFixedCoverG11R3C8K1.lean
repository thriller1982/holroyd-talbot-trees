module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C8P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P16_ok :
    gf11R3C8P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P17_ok :
    gf11R3C8P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P18_ok :
    gf11R3C8P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P19_ok :
    gf11R3C8P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P20_ok :
    gf11R3C8P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P21_ok :
    gf11R3C8P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P22_ok :
    gf11R3C8P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P23_ok :
    gf11R3C8P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P24_ok :
    gf11R3C8P24.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P25_ok :
    gf11R3C8P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P26_ok :
    gf11R3C8P26.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C8P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C8P27_ok :
    gf11R3C8P27.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (47/100) (141/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C8K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C8P16 gf11R3C8P17) (.split 1 gf11R3C8P18 gf11R3C8P19)) (.split 0 (.split 1 gf11R3C8P20 gf11R3C8P21) (.split 1 gf11R3C8P22 gf11R3C8P23))) (.split 1 (.split 1 gf11R3C8P24 gf11R3C8P25) (.split 1 gf11R3C8P26 gf11R3C8P27)))
theorem gf11R3C8K1_ok : gf11R3C8K1.valid (fun B w=>(gf11TightChecker (dualRow 3) (47/100) (141/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R3C8P16_ok,gf11R3C8P17_ok⟩,⟨gf11R3C8P18_ok,gf11R3C8P19_ok⟩⟩,⟨⟨gf11R3C8P20_ok,gf11R3C8P21_ok⟩,⟨gf11R3C8P22_ok,gf11R3C8P23_ok⟩⟩⟩,⟨⟨gf11R3C8P24_ok,gf11R3C8P25_ok⟩,⟨gf11R3C8P26_ok,gf11R3C8P27_ok⟩⟩⟩
#print axioms gf11R3C8K1_ok
end HTTrees.SpectralCert
