module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C6P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P16_ok :
    gf11R1C6P16.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P17_ok :
    gf11R1C6P17.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P18_ok :
    gf11R1C6P18.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P19_ok :
    gf11R1C6P19.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P20_ok :
    gf11R1C6P20.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P21_ok :
    gf11R1C6P21.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P22_ok :
    gf11R1C6P22.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P23_ok :
    gf11R1C6P23.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P24_ok :
    gf11R1C6P24.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P25_ok :
    gf11R1C6P25.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P26_ok :
    gf11R1C6P26.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P27_ok :
    gf11R1C6P27.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P28_ok :
    gf11R1C6P28.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P29_ok :
    gf11R1C6P29.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P30_ok :
    gf11R1C6P30.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P31_ok :
    gf11R1C6P31.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P32_ok :
    gf11R1C6P32.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P33_ok :
    gf11R1C6P33.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C6P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C6P34_ok :
    gf11R1C6P34.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C6K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 gf11R1C6P16 gf11R1C6P17) (.split 0 gf11R1C6P18 gf11R1C6P19)) (.split 0 gf11R1C6P20 (.split 1 gf11R1C6P21 gf11R1C6P22))) (.split 1 (.split 0 (.split 1 gf11R1C6P23 gf11R1C6P24) (.split 1 gf11R1C6P25 (.split 0 gf11R1C6P26 gf11R1C6P27))) (.split 0 (.split 1 gf11R1C6P28 gf11R1C6P29) (.split 1 (.split 0 gf11R1C6P30 gf11R1C6P31) (.split 0 gf11R1C6P32 (.split 2 gf11R1C6P33 gf11R1C6P34))))))
theorem gf11R1C6K1_ok : gf11R1C6K1.valid (fun B w=>(gf11TightChecker (dualRow 1) (23/50) (69/100)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R1C6P16_ok,gf11R1C6P17_ok⟩,⟨gf11R1C6P18_ok,gf11R1C6P19_ok⟩⟩,⟨gf11R1C6P20_ok,⟨gf11R1C6P21_ok,gf11R1C6P22_ok⟩⟩⟩,⟨⟨⟨gf11R1C6P23_ok,gf11R1C6P24_ok⟩,⟨gf11R1C6P25_ok,⟨gf11R1C6P26_ok,gf11R1C6P27_ok⟩⟩⟩,⟨⟨gf11R1C6P28_ok,gf11R1C6P29_ok⟩,⟨⟨gf11R1C6P30_ok,gf11R1C6P31_ok⟩,⟨gf11R1C6P32_ok,⟨gf11R1C6P33_ok,gf11R1C6P34_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R1C6K1_ok
end HTTrees.SpectralCert
