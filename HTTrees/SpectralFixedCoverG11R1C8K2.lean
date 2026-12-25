module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C8P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P44_ok :
    gf11R1C8P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P45_ok :
    gf11R1C8P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P46_ok :
    gf11R1C8P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P47_ok :
    gf11R1C8P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P48_ok :
    gf11R1C8P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P49_ok :
    gf11R1C8P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P50_ok :
    gf11R1C8P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P51_ok :
    gf11R1C8P51.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P52_ok :
    gf11R1C8P52.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P53_ok :
    gf11R1C8P53.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P54_ok :
    gf11R1C8P54.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P55_ok :
    gf11R1C8P55.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P56_ok :
    gf11R1C8P56.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P57_ok :
    gf11R1C8P57.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P58_ok :
    gf11R1C8P58.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P59_ok :
    gf11R1C8P59.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P60_ok :
    gf11R1C8P60.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C8P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C8P61_ok :
    gf11R1C8P61.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (47/100) (141/200)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C8K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R1C8P44 gf11R1C8P45) gf11R1C8P46) (.split 1 (.split 0 (.split 1 gf11R1C8P47 gf11R1C8P48) (.split 1 (.split 0 gf11R1C8P49 (.split 2 gf11R1C8P50 gf11R1C8P51)) (.split 0 gf11R1C8P52 gf11R1C8P53))) (.split 0 gf11R1C8P54 (.split 1 gf11R1C8P55 gf11R1C8P56)))) (.split 0 (.split 1 gf11R1C8P57 gf11R1C8P58) (.split 1 (.split 0 gf11R1C8P59 gf11R1C8P60) gf11R1C8P61)))
theorem gf11R1C8K2_ok : gf11R1C8K2.valid (fun B w=>(gf11TightChecker (dualRow 1) (47/100) (141/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R1C8P44_ok,gf11R1C8P45_ok⟩,gf11R1C8P46_ok⟩,⟨⟨⟨gf11R1C8P47_ok,gf11R1C8P48_ok⟩,⟨⟨gf11R1C8P49_ok,⟨gf11R1C8P50_ok,gf11R1C8P51_ok⟩⟩,⟨gf11R1C8P52_ok,gf11R1C8P53_ok⟩⟩⟩,⟨gf11R1C8P54_ok,⟨gf11R1C8P55_ok,gf11R1C8P56_ok⟩⟩⟩⟩,⟨⟨gf11R1C8P57_ok,gf11R1C8P58_ok⟩,⟨⟨gf11R1C8P59_ok,gf11R1C8P60_ok⟩,gf11R1C8P61_ok⟩⟩⟩
#print axioms gf11R1C8K2_ok
end HTTrees.SpectralCert
