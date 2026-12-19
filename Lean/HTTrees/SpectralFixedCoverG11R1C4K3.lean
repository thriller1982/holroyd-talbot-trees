module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C4P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P37_ok :
    gf11R1C4P37.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P38_ok :
    gf11R1C4P38.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P39_ok :
    gf11R1C4P39.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P40_ok :
    gf11R1C4P40.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P41_ok :
    gf11R1C4P41.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P42_ok :
    gf11R1C4P42.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P43_ok :
    gf11R1C4P43.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P44_ok :
    gf11R1C4P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P45_ok :
    gf11R1C4P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P46_ok :
    gf11R1C4P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P47_ok :
    gf11R1C4P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P48 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P48_ok :
    gf11R1C4P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P49_ok :
    gf11R1C4P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P50_ok :
    gf11R1C4P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P51_ok :
    gf11R1C4P51.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P52_ok :
    gf11R1C4P52.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P53_ok :
    gf11R1C4P53.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((549/160),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P54_ok :
    gf11R1C4P54.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P55_ok :
    gf11R1C4P55.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P56 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P56_ok :
    gf11R1C4P56.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C4K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R1C4P37 gf11R1C4P38) (.split 0 gf11R1C4P39 gf11R1C4P40)) (.split 1 (.split 0 (.split 2 gf11R1C4P41 (.split 0 gf11R1C4P42 gf11R1C4P43)) (.split 2 (.split 0 gf11R1C4P44 gf11R1C4P45) (.split 0 (.split 1 gf11R1C4P46 gf11R1C4P47) gf11R1C4P48))) (.split 0 (.split 2 gf11R1C4P49 (.split 1 gf11R1C4P50 gf11R1C4P51)) (.split 2 (.split 1 gf11R1C4P52 gf11R1C4P53) (.split 0 (.split 1 gf11R1C4P54 gf11R1C4P55) gf11R1C4P56)))))
theorem gf11R1C4K3_ok : gf11R1C4K3.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := ⟨⟨⟨gf11R1C4P37_ok,gf11R1C4P38_ok⟩,⟨gf11R1C4P39_ok,gf11R1C4P40_ok⟩⟩,⟨⟨⟨gf11R1C4P41_ok,⟨gf11R1C4P42_ok,gf11R1C4P43_ok⟩⟩,⟨⟨gf11R1C4P44_ok,gf11R1C4P45_ok⟩,⟨⟨gf11R1C4P46_ok,gf11R1C4P47_ok⟩,gf11R1C4P48_ok⟩⟩⟩,⟨⟨gf11R1C4P49_ok,⟨gf11R1C4P50_ok,gf11R1C4P51_ok⟩⟩,⟨⟨gf11R1C4P52_ok,gf11R1C4P53_ok⟩,⟨⟨gf11R1C4P54_ok,gf11R1C4P55_ok⟩,gf11R1C4P56_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C4K3_ok
end HTTrees.SpectralCert
