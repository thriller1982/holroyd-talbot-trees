module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C6P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P35_ok :
    gf11R1C6P35.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P36_ok :
    gf11R1C6P36.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P37_ok :
    gf11R1C6P37.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P38_ok :
    gf11R1C6P38.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P39_ok :
    gf11R1C6P39.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P40_ok :
    gf11R1C6P40.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P41_ok :
    gf11R1C6P41.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P42_ok :
    gf11R1C6P42.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P43_ok :
    gf11R1C6P43.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P44_ok :
    gf11R1C6P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P45_ok :
    gf11R1C6P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P46_ok :
    gf11R1C6P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P47_ok :
    gf11R1C6P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P48_ok :
    gf11R1C6P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P49_ok :
    gf11R1C6P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P50_ok :
    gf11R1C6P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P51_ok :
    gf11R1C6P51.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C6K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R1C6P35 gf11R1C6P36) gf11R1C6P37) (.split 1 (.split 0 (.split 1 gf11R1C6P38 gf11R1C6P39) (.split 1 (.split 0 gf11R1C6P40 gf11R1C6P41) (.split 0 gf11R1C6P42 gf11R1C6P43))) (.split 0 gf11R1C6P44 (.split 1 gf11R1C6P45 gf11R1C6P46)))) (.split 0 (.split 1 gf11R1C6P47 gf11R1C6P48) (.split 1 (.split 0 gf11R1C6P49 gf11R1C6P50) gf11R1C6P51)))
theorem gf11R1C6K2_ok : gf11R1C6K2.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R1C6P35_ok,gf11R1C6P36_ok⟩,gf11R1C6P37_ok⟩,⟨⟨⟨gf11R1C6P38_ok,gf11R1C6P39_ok⟩,⟨⟨gf11R1C6P40_ok,gf11R1C6P41_ok⟩,⟨gf11R1C6P42_ok,gf11R1C6P43_ok⟩⟩⟩,⟨gf11R1C6P44_ok,⟨gf11R1C6P45_ok,gf11R1C6P46_ok⟩⟩⟩⟩,⟨⟨gf11R1C6P47_ok,gf11R1C6P48_ok⟩,⟨⟨gf11R1C6P49_ok,gf11R1C6P50_ok⟩,gf11R1C6P51_ok⟩⟩⟩
#print axioms gf11R1C6K2_ok
end HTTrees.SpectralCert
