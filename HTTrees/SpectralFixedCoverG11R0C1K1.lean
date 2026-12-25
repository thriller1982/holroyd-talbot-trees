module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C1P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P16_ok :
    gf11R0C1P16.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P17_ok :
    gf11R0C1P17.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P18_ok :
    gf11R0C1P18.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P19_ok :
    gf11R0C1P19.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P20_ok :
    gf11R0C1P20.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P21_ok :
    gf11R0C1P21.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P22_ok :
    gf11R0C1P22.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P23_ok :
    gf11R0C1P23.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P24_ok :
    gf11R0C1P24.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P25_ok :
    gf11R0C1P25.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P26_ok :
    gf11R0C1P26.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P27_ok :
    gf11R0C1P27.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P28_ok :
    gf11R0C1P28.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P29_ok :
    gf11R0C1P29.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P30_ok :
    gf11R0C1P30.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P31_ok :
    gf11R0C1P31.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P32_ok :
    gf11R0C1P32.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P33_ok :
    gf11R0C1P33.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P34_ok :
    gf11R0C1P34.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C1P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C1P35_ok :
    gf11R0C1P35.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (11/25) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C1K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R0C1P16 gf11R0C1P17) (.split 1 gf11R0C1P18 gf11R0C1P19)) (.split 0 (.split 1 gf11R0C1P20 gf11R0C1P21) (.split 1 gf11R0C1P22 gf11R0C1P23))) (.split 1 (.split 1 (.split 0 gf11R0C1P24 (.split 0 gf11R0C1P25 gf11R0C1P26)) (.split 0 gf11R0C1P27 (.split 0 gf11R0C1P28 gf11R0C1P29))) (.split 0 (.split 1 gf11R0C1P30 gf11R0C1P31) (.split 1 (.split 0 gf11R0C1P32 gf11R0C1P33) (.split 0 gf11R0C1P34 gf11R0C1P35)))))
theorem gf11R0C1K1_ok : gf11R0C1K1.valid (fun B w=>(gf11Checker (dualRow 0) (11/25) (131/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R0C1P16_ok,gf11R0C1P17_ok⟩,⟨gf11R0C1P18_ok,gf11R0C1P19_ok⟩⟩,⟨⟨gf11R0C1P20_ok,gf11R0C1P21_ok⟩,⟨gf11R0C1P22_ok,gf11R0C1P23_ok⟩⟩⟩,⟨⟨⟨gf11R0C1P24_ok,⟨gf11R0C1P25_ok,gf11R0C1P26_ok⟩⟩,⟨gf11R0C1P27_ok,⟨gf11R0C1P28_ok,gf11R0C1P29_ok⟩⟩⟩,⟨⟨gf11R0C1P30_ok,gf11R0C1P31_ok⟩,⟨⟨gf11R0C1P32_ok,gf11R0C1P33_ok⟩,⟨gf11R0C1P34_ok,gf11R0C1P35_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C1K1_ok
end HTTrees.SpectralCert
