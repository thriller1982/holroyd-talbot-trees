module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C2P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P27_ok :
    gf11R1C2P27.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P28_ok :
    gf11R1C2P28.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P29_ok :
    gf11R1C2P29.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P30_ok :
    gf11R1C2P30.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P31_ok :
    gf11R1C2P31.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P32_ok :
    gf11R1C2P32.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P33_ok :
    gf11R1C2P33.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P34_ok :
    gf11R1C2P34.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P35_ok :
    gf11R1C2P35.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P36_ok :
    gf11R1C2P36.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P37_ok :
    gf11R1C2P37.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P38_ok :
    gf11R1C2P38.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P39_ok :
    gf11R1C2P39.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P40 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C2P40_ok :
    gf11R1C2P40.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P41_ok :
    gf11R1C2P41.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P42 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C2P42_ok :
    gf11R1C2P42.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P43_ok :
    gf11R1C2P43.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P44_ok :
    gf11R1C2P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P45_ok :
    gf11R1C2P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P46_ok :
    gf11R1C2P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P47_ok :
    gf11R1C2P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P48_ok :
    gf11R1C2P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C2P49_ok :
    gf11R1C2P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C2P50 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C2P50_ok :
    gf11R1C2P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C2K2 : Cover (Fin 3) Bool := (.split 0 (.split 0 (.split 1 gf11R1C2P27 gf11R1C2P28) (.split 1 gf11R1C2P29 gf11R1C2P30)) (.split 0 (.split 1 (.split 0 gf11R1C2P31 gf11R1C2P32) (.split 0 gf11R1C2P33 gf11R1C2P34)) (.split 1 (.split 0 (.split 2 gf11R1C2P35 gf11R1C2P36) (.split 2 (.split 0 gf11R1C2P37 gf11R1C2P38) (.split 1 (.split 0 gf11R1C2P39 gf11R1C2P40) (.split 0 gf11R1C2P41 gf11R1C2P42)))) (.split 0 (.split 2 gf11R1C2P43 (.split 0 gf11R1C2P44 gf11R1C2P45)) (.split 2 (.split 0 gf11R1C2P46 gf11R1C2P47) (.split 0 (.split 1 gf11R1C2P48 gf11R1C2P49) gf11R1C2P50))))))
theorem gf11R1C2K2_ok : gf11R1C2K2.valid (fun B w=>(gf11TightChecker (dualRow 1) (11/25) (133/200)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitHi 1) := ⟨⟨⟨gf11R1C2P27_ok,gf11R1C2P28_ok⟩,⟨gf11R1C2P29_ok,gf11R1C2P30_ok⟩⟩,⟨⟨⟨gf11R1C2P31_ok,gf11R1C2P32_ok⟩,⟨gf11R1C2P33_ok,gf11R1C2P34_ok⟩⟩,⟨⟨⟨gf11R1C2P35_ok,gf11R1C2P36_ok⟩,⟨⟨gf11R1C2P37_ok,gf11R1C2P38_ok⟩,⟨⟨gf11R1C2P39_ok,gf11R1C2P40_ok⟩,⟨gf11R1C2P41_ok,gf11R1C2P42_ok⟩⟩⟩⟩,⟨⟨gf11R1C2P43_ok,⟨gf11R1C2P44_ok,gf11R1C2P45_ok⟩⟩,⟨⟨gf11R1C2P46_ok,gf11R1C2P47_ok⟩,⟨⟨gf11R1C2P48_ok,gf11R1C2P49_ok⟩,gf11R1C2P50_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R1C2K2_ok
end HTTrees.SpectralCert
