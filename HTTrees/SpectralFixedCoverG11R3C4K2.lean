module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C4P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P25_ok :
    gf11R3C4P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P26_ok :
    gf11R3C4P26.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P27_ok :
    gf11R3C4P27.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P28_ok :
    gf11R3C4P28.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P29_ok :
    gf11R3C4P29.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P30_ok :
    gf11R3C4P30.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P31_ok :
    gf11R3C4P31.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P32_ok :
    gf11R3C4P32.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P33_ok :
    gf11R3C4P33.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P34_ok :
    gf11R3C4P34.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P35_ok :
    gf11R3C4P35.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P36_ok :
    gf11R3C4P36.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P37_ok :
    gf11R3C4P37.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P38_ok :
    gf11R3C4P38.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P39_ok :
    gf11R3C4P39.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P40_ok :
    gf11R3C4P40.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P41_ok :
    gf11R3C4P41.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P42_ok :
    gf11R3C4P42.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P43_ok :
    gf11R3C4P43.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P44_ok :
    gf11R3C4P44.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P45_ok :
    gf11R3C4P45.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P46_ok :
    gf11R3C4P46.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P47_ok :
    gf11R3C4P47.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C4P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C4P48_ok :
    gf11R3C4P48.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C4K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C4P25 gf11R3C4P26) (.split 1 gf11R3C4P27 gf11R3C4P28)) (.split 0 (.split 1 gf11R3C4P29 gf11R3C4P30) (.split 1 gf11R3C4P31 gf11R3C4P32))) (.split 1 (.split 0 (.split 1 gf11R3C4P33 gf11R3C4P34) (.split 1 gf11R3C4P35 gf11R3C4P36)) (.split 0 (.split 1 gf11R3C4P37 gf11R3C4P38) (.split 1 gf11R3C4P39 gf11R3C4P40)))) (.split 0 (.split 1 (.split 1 gf11R3C4P41 gf11R3C4P42) gf11R3C4P43) (.split 1 (.split 0 gf11R3C4P44 (.split 1 gf11R3C4P45 gf11R3C4P46)) (.split 0 gf11R3C4P47 gf11R3C4P48))))
theorem gf11R3C4K2_ok : gf11R3C4K2.valid (fun B w=>(gf11TightChecker (dualRow 3) (9/20) (17/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R3C4P25_ok,gf11R3C4P26_ok⟩,⟨gf11R3C4P27_ok,gf11R3C4P28_ok⟩⟩,⟨⟨gf11R3C4P29_ok,gf11R3C4P30_ok⟩,⟨gf11R3C4P31_ok,gf11R3C4P32_ok⟩⟩⟩,⟨⟨⟨gf11R3C4P33_ok,gf11R3C4P34_ok⟩,⟨gf11R3C4P35_ok,gf11R3C4P36_ok⟩⟩,⟨⟨gf11R3C4P37_ok,gf11R3C4P38_ok⟩,⟨gf11R3C4P39_ok,gf11R3C4P40_ok⟩⟩⟩⟩,⟨⟨⟨gf11R3C4P41_ok,gf11R3C4P42_ok⟩,gf11R3C4P43_ok⟩,⟨⟨gf11R3C4P44_ok,⟨gf11R3C4P45_ok,gf11R3C4P46_ok⟩⟩,⟨gf11R3C4P47_ok,gf11R3C4P48_ok⟩⟩⟩⟩
#print axioms gf11R3C4K2_ok
end HTTrees.SpectralCert
