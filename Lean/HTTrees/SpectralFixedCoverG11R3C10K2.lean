module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C10P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P30_ok :
    gf11R3C10P30.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P31_ok :
    gf11R3C10P31.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P32_ok :
    gf11R3C10P32.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P33_ok :
    gf11R3C10P33.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P34_ok :
    gf11R3C10P34.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P35_ok :
    gf11R3C10P35.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P36_ok :
    gf11R3C10P36.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P37_ok :
    gf11R3C10P37.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P38_ok :
    gf11R3C10P38.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P39_ok :
    gf11R3C10P39.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P40_ok :
    gf11R3C10P40.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P41_ok :
    gf11R3C10P41.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P42_ok :
    gf11R3C10P42.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P43_ok :
    gf11R3C10P43.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P44_ok :
    gf11R3C10P44.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P45_ok :
    gf11R3C10P45.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P46_ok :
    gf11R3C10P46.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P47_ok :
    gf11R3C10P47.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C10K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 (.split 0 gf11R3C10P30 gf11R3C10P31) (.split 0 gf11R3C10P32 gf11R3C10P33)) (.split 1 gf11R3C10P34 gf11R3C10P35)) (.split 0 (.split 1 (.split 0 gf11R3C10P36 gf11R3C10P37) gf11R3C10P38) (.split 1 gf11R3C10P39 gf11R3C10P40))) (.split 1 (.split 0 (.split 1 gf11R3C10P41 gf11R3C10P42) gf11R3C10P43) (.split 0 (.split 1 gf11R3C10P44 gf11R3C10P45) (.split 1 gf11R3C10P46 gf11R3C10P47))))
theorem gf11R3C10K2_ok : gf11R3C10K2.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨⟨gf11R3C10P30_ok,gf11R3C10P31_ok⟩,⟨gf11R3C10P32_ok,gf11R3C10P33_ok⟩⟩,⟨gf11R3C10P34_ok,gf11R3C10P35_ok⟩⟩,⟨⟨⟨gf11R3C10P36_ok,gf11R3C10P37_ok⟩,gf11R3C10P38_ok⟩,⟨gf11R3C10P39_ok,gf11R3C10P40_ok⟩⟩⟩,⟨⟨⟨gf11R3C10P41_ok,gf11R3C10P42_ok⟩,gf11R3C10P43_ok⟩,⟨⟨gf11R3C10P44_ok,gf11R3C10P45_ok⟩,⟨gf11R3C10P46_ok,gf11R3C10P47_ok⟩⟩⟩⟩
#print axioms gf11R3C10K2_ok
end HTTrees.SpectralCert
