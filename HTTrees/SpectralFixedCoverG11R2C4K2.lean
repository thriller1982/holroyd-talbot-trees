module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C4P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P36_ok :
    gf11R2C4P36.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P37_ok :
    gf11R2C4P37.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P38_ok :
    gf11R2C4P38.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P39_ok :
    gf11R2C4P39.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P40_ok :
    gf11R2C4P40.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P41_ok :
    gf11R2C4P41.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P42_ok :
    gf11R2C4P42.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P43_ok :
    gf11R2C4P43.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P44_ok :
    gf11R2C4P44.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P45_ok :
    gf11R2C4P45.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P46 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C4P46_ok :
    gf11R2C4P46.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P47_ok :
    gf11R2C4P47.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P48_ok :
    gf11R2C4P48.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P49_ok :
    gf11R2C4P49.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P50_ok :
    gf11R2C4P50.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P51_ok :
    gf11R2C4P51.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P52_ok :
    gf11R2C4P52.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P53_ok :
    gf11R2C4P53.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P54_ok :
    gf11R2C4P54.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P55_ok :
    gf11R2C4P55.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C4P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C4P56_ok :
    gf11R2C4P56.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C4K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R2C4P36 (.split 1 gf11R2C4P37 gf11R2C4P38)) (.split 0 gf11R2C4P39 gf11R2C4P40)) (.split 1 (.split 0 (.split 1 gf11R2C4P41 gf11R2C4P42) (.split 1 (.split 0 gf11R2C4P43 (.split 2 gf11R2C4P44 (.split 0 gf11R2C4P45 gf11R2C4P46))) (.split 0 gf11R2C4P47 (.split 2 gf11R2C4P48 (.split 1 gf11R2C4P49 gf11R2C4P50))))) (.split 0 (.split 1 gf11R2C4P51 gf11R2C4P52) (.split 1 (.split 0 gf11R2C4P53 (.split 2 gf11R2C4P54 gf11R2C4P55)) gf11R2C4P56))))
theorem gf11R2C4K2_ok : gf11R2C4K2.valid (fun B w=>(gf11TightChecker (dualRow 2) (9/20) (17/25)) B w=true) ((rootG11.splitHi 1).splitLo 1) := ⟨⟨⟨gf11R2C4P36_ok,⟨gf11R2C4P37_ok,gf11R2C4P38_ok⟩⟩,⟨gf11R2C4P39_ok,gf11R2C4P40_ok⟩⟩,⟨⟨⟨gf11R2C4P41_ok,gf11R2C4P42_ok⟩,⟨⟨gf11R2C4P43_ok,⟨gf11R2C4P44_ok,⟨gf11R2C4P45_ok,gf11R2C4P46_ok⟩⟩⟩,⟨gf11R2C4P47_ok,⟨gf11R2C4P48_ok,⟨gf11R2C4P49_ok,gf11R2C4P50_ok⟩⟩⟩⟩⟩,⟨⟨gf11R2C4P51_ok,gf11R2C4P52_ok⟩,⟨⟨gf11R2C4P53_ok,⟨gf11R2C4P54_ok,gf11R2C4P55_ok⟩⟩,gf11R2C4P56_ok⟩⟩⟩⟩
#print axioms gf11R2C4K2_ok
end HTTrees.SpectralCert
