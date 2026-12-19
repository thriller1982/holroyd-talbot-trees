module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C2P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P24_ok :
    gf11R3C2P24.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P25_ok :
    gf11R3C2P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P26_ok :
    gf11R3C2P26.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P27_ok :
    gf11R3C2P27.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P28_ok :
    gf11R3C2P28.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P29_ok :
    gf11R3C2P29.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P30_ok :
    gf11R3C2P30.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P31_ok :
    gf11R3C2P31.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P32_ok :
    gf11R3C2P32.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P33_ok :
    gf11R3C2P33.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P34_ok :
    gf11R3C2P34.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P35_ok :
    gf11R3C2P35.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P36_ok :
    gf11R3C2P36.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P37_ok :
    gf11R3C2P37.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P38_ok :
    gf11R3C2P38.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P39_ok :
    gf11R3C2P39.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P40_ok :
    gf11R3C2P40.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P41_ok :
    gf11R3C2P41.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P42_ok :
    gf11R3C2P42.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P43_ok :
    gf11R3C2P43.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P44_ok :
    gf11R3C2P44.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P45_ok :
    gf11R3C2P45.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P46_ok :
    gf11R3C2P46.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C2P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C2P47_ok :
    gf11R3C2P47.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (133/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C2K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C2P24 gf11R3C2P25) (.split 1 gf11R3C2P26 gf11R3C2P27)) (.split 0 (.split 1 gf11R3C2P28 gf11R3C2P29) (.split 1 gf11R3C2P30 gf11R3C2P31))) (.split 1 (.split 0 (.split 1 gf11R3C2P32 gf11R3C2P33) (.split 1 gf11R3C2P34 gf11R3C2P35)) (.split 0 (.split 1 gf11R3C2P36 gf11R3C2P37) (.split 1 gf11R3C2P38 gf11R3C2P39)))) (.split 0 (.split 1 (.split 1 gf11R3C2P40 gf11R3C2P41) gf11R3C2P42) (.split 1 (.split 0 gf11R3C2P43 (.split 1 gf11R3C2P44 gf11R3C2P45)) (.split 0 gf11R3C2P46 gf11R3C2P47))))
theorem gf11R3C2K1_ok : gf11R3C2K1.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (133/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R3C2P24_ok,gf11R3C2P25_ok⟩,⟨gf11R3C2P26_ok,gf11R3C2P27_ok⟩⟩,⟨⟨gf11R3C2P28_ok,gf11R3C2P29_ok⟩,⟨gf11R3C2P30_ok,gf11R3C2P31_ok⟩⟩⟩,⟨⟨⟨gf11R3C2P32_ok,gf11R3C2P33_ok⟩,⟨gf11R3C2P34_ok,gf11R3C2P35_ok⟩⟩,⟨⟨gf11R3C2P36_ok,gf11R3C2P37_ok⟩,⟨gf11R3C2P38_ok,gf11R3C2P39_ok⟩⟩⟩⟩,⟨⟨⟨gf11R3C2P40_ok,gf11R3C2P41_ok⟩,gf11R3C2P42_ok⟩,⟨⟨gf11R3C2P43_ok,⟨gf11R3C2P44_ok,gf11R3C2P45_ok⟩⟩,⟨gf11R3C2P46_ok,gf11R3C2P47_ok⟩⟩⟩⟩
#print axioms gf11R3C2K1_ok
end HTTrees.SpectralCert
