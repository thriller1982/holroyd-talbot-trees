module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C2P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P33_ok :
    gf11R2C2P33.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P34_ok :
    gf11R2C2P34.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P35_ok :
    gf11R2C2P35.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P36_ok :
    gf11R2C2P36.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P37_ok :
    gf11R2C2P37.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P38_ok :
    gf11R2C2P38.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P39_ok :
    gf11R2C2P39.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P40_ok :
    gf11R2C2P40.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P41_ok :
    gf11R2C2P41.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P42_ok :
    gf11R2C2P42.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P43 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C2P43_ok :
    gf11R2C2P43.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P44_ok :
    gf11R2C2P44.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P45_ok :
    gf11R2C2P45.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P46_ok :
    gf11R2C2P46.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P47_ok :
    gf11R2C2P47.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P48_ok :
    gf11R2C2P48.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P49_ok :
    gf11R2C2P49.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P50_ok :
    gf11R2C2P50.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P51_ok :
    gf11R2C2P51.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P52_ok :
    gf11R2C2P52.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P53_ok :
    gf11R2C2P53.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C2P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C2P54_ok :
    gf11R2C2P54.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (11/25) (133/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C2K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R2C2P33 (.split 1 gf11R2C2P34 gf11R2C2P35)) (.split 0 gf11R2C2P36 gf11R2C2P37)) (.split 1 (.split 0 (.split 1 gf11R2C2P38 gf11R2C2P39) (.split 1 (.split 0 gf11R2C2P40 (.split 2 gf11R2C2P41 (.split 0 gf11R2C2P42 gf11R2C2P43))) (.split 0 gf11R2C2P44 (.split 2 gf11R2C2P45 (.split 1 gf11R2C2P46 gf11R2C2P47))))) (.split 0 (.split 1 gf11R2C2P48 gf11R2C2P49) (.split 1 (.split 0 gf11R2C2P50 (.split 2 gf11R2C2P51 gf11R2C2P52)) (.split 0 gf11R2C2P53 gf11R2C2P54)))))
theorem gf11R2C2K2_ok : gf11R2C2K2.valid (fun B w=>(gf11TightChecker (dualRow 2) (11/25) (133/200)) B w=true) ((rootG11.splitHi 1).splitLo 1) := ⟨⟨⟨gf11R2C2P33_ok,⟨gf11R2C2P34_ok,gf11R2C2P35_ok⟩⟩,⟨gf11R2C2P36_ok,gf11R2C2P37_ok⟩⟩,⟨⟨⟨gf11R2C2P38_ok,gf11R2C2P39_ok⟩,⟨⟨gf11R2C2P40_ok,⟨gf11R2C2P41_ok,⟨gf11R2C2P42_ok,gf11R2C2P43_ok⟩⟩⟩,⟨gf11R2C2P44_ok,⟨gf11R2C2P45_ok,⟨gf11R2C2P46_ok,gf11R2C2P47_ok⟩⟩⟩⟩⟩,⟨⟨gf11R2C2P48_ok,gf11R2C2P49_ok⟩,⟨⟨gf11R2C2P50_ok,⟨gf11R2C2P51_ok,gf11R2C2P52_ok⟩⟩,⟨gf11R2C2P53_ok,gf11R2C2P54_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C2K2_ok
end HTTrees.SpectralCert
