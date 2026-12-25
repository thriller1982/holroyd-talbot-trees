module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C0P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P30_ok :
    gf11R3C0P30.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P31_ok :
    gf11R3C0P31.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P32_ok :
    gf11R3C0P32.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P33_ok :
    gf11R3C0P33.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P34_ok :
    gf11R3C0P34.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P35_ok :
    gf11R3C0P35.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P36_ok :
    gf11R3C0P36.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P37_ok :
    gf11R3C0P37.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P38_ok :
    gf11R3C0P38.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P39_ok :
    gf11R3C0P39.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P40_ok :
    gf11R3C0P40.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C0K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R3C0P30 gf11R3C0P31) (.split 1 (.split 2 gf11R3C0P32 gf11R3C0P33) (.split 2 gf11R3C0P34 gf11R3C0P35))) (.split 0 (.split 1 gf11R3C0P36 gf11R3C0P37) (.split 1 (.split 2 gf11R3C0P38 gf11R3C0P39) gf11R3C0P40)))
theorem gf11R3C0K2_ok : gf11R3C0K2.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((rootG11.splitHi 1).splitLo 1).splitLo 0) := ⟨⟨⟨gf11R3C0P30_ok,gf11R3C0P31_ok⟩,⟨⟨gf11R3C0P32_ok,gf11R3C0P33_ok⟩,⟨gf11R3C0P34_ok,gf11R3C0P35_ok⟩⟩⟩,⟨⟨gf11R3C0P36_ok,gf11R3C0P37_ok⟩,⟨⟨gf11R3C0P38_ok,gf11R3C0P39_ok⟩,gf11R3C0P40_ok⟩⟩⟩
#print axioms gf11R3C0K2_ok
end HTTrees.SpectralCert
