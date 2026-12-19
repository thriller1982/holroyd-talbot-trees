module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C11P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P29_ok :
    gf11R3C11P29.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P30_ok :
    gf11R3C11P30.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P31_ok :
    gf11R3C11P31.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P32_ok :
    gf11R3C11P32.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P33_ok :
    gf11R3C11P33.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P34_ok :
    gf11R3C11P34.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P35_ok :
    gf11R3C11P35.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P36_ok :
    gf11R3C11P36.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P37_ok :
    gf11R3C11P37.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P38_ok :
    gf11R3C11P38.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P39_ok :
    gf11R3C11P39.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C11K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R3C11P29 gf11R3C11P30) gf11R3C11P31) (.split 1 (.split 0 gf11R3C11P32 gf11R3C11P33) (.split 0 gf11R3C11P34 gf11R3C11P35))) (.split 0 (.split 1 gf11R3C11P36 gf11R3C11P37) (.split 1 gf11R3C11P38 gf11R3C11P39)))
theorem gf11R3C11K2_ok : gf11R3C11K2.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R3C11P29_ok,gf11R3C11P30_ok⟩,gf11R3C11P31_ok⟩,⟨⟨gf11R3C11P32_ok,gf11R3C11P33_ok⟩,⟨gf11R3C11P34_ok,gf11R3C11P35_ok⟩⟩⟩,⟨⟨gf11R3C11P36_ok,gf11R3C11P37_ok⟩,⟨gf11R3C11P38_ok,gf11R3C11P39_ok⟩⟩⟩
#print axioms gf11R3C11K2_ok
end HTTrees.SpectralCert
