module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C8P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P22_ok :
    gf11R2C8P22.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P23_ok :
    gf11R2C8P23.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P24_ok :
    gf11R2C8P24.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P25_ok :
    gf11R2C8P25.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P26_ok :
    gf11R2C8P26.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P27_ok :
    gf11R2C8P27.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P28_ok :
    gf11R2C8P28.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P29_ok :
    gf11R2C8P29.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P30_ok :
    gf11R2C8P30.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P31_ok :
    gf11R2C8P31.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P32_ok :
    gf11R2C8P32.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P33_ok :
    gf11R2C8P33.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P34_ok :
    gf11R2C8P34.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P35_ok :
    gf11R2C8P35.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P36_ok :
    gf11R2C8P36.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P37_ok :
    gf11R2C8P37.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C8P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C8P38_ok :
    gf11R2C8P38.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C8K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R2C8P22 gf11R2C8P23) (.split 0 gf11R2C8P24 gf11R2C8P25)) (.split 1 (.split 0 gf11R2C8P26 gf11R2C8P27) (.split 0 gf11R2C8P28 gf11R2C8P29))) (.split 0 (.split 1 (.split 0 gf11R2C8P30 gf11R2C8P31) (.split 0 gf11R2C8P32 gf11R2C8P33)) (.split 0 (.split 1 gf11R2C8P34 gf11R2C8P35) (.split 1 gf11R2C8P36 (.split 0 gf11R2C8P37 gf11R2C8P38)))))
theorem gf11R2C8K1_ok : gf11R2C8K1.valid (fun B w=>(gf11TightChecker (dualRow 2) (47/100) (141/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R2C8P22_ok,gf11R2C8P23_ok⟩,⟨gf11R2C8P24_ok,gf11R2C8P25_ok⟩⟩,⟨⟨gf11R2C8P26_ok,gf11R2C8P27_ok⟩,⟨gf11R2C8P28_ok,gf11R2C8P29_ok⟩⟩⟩,⟨⟨⟨gf11R2C8P30_ok,gf11R2C8P31_ok⟩,⟨gf11R2C8P32_ok,gf11R2C8P33_ok⟩⟩,⟨⟨gf11R2C8P34_ok,gf11R2C8P35_ok⟩,⟨gf11R2C8P36_ok,⟨gf11R2C8P37_ok,gf11R2C8P38_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C8K1_ok
end HTTrees.SpectralCert
