module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C3P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P17_ok :
    gf11R0C3P17.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P18_ok :
    gf11R0C3P18.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P19_ok :
    gf11R0C3P19.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P20_ok :
    gf11R0C3P20.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P21_ok :
    gf11R0C3P21.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P22_ok :
    gf11R0C3P22.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P23_ok :
    gf11R0C3P23.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P24_ok :
    gf11R0C3P24.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P25_ok :
    gf11R0C3P25.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P26_ok :
    gf11R0C3P26.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P27_ok :
    gf11R0C3P27.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P28_ok :
    gf11R0C3P28.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P29_ok :
    gf11R0C3P29.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P30_ok :
    gf11R0C3P30.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P31_ok :
    gf11R0C3P31.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C3P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C3P32_ok :
    gf11R0C3P32.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C3K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R0C3P17 gf11R0C3P18) (.split 1 gf11R0C3P19 gf11R0C3P20)) (.split 0 (.split 1 gf11R0C3P21 gf11R0C3P22) (.split 1 gf11R0C3P23 gf11R0C3P24))) (.split 1 (.split 1 (.split 0 gf11R0C3P25 gf11R0C3P26) (.split 0 gf11R0C3P27 gf11R0C3P28)) (.split 0 (.split 1 gf11R0C3P29 gf11R0C3P30) (.split 1 gf11R0C3P31 gf11R0C3P32))))
theorem gf11R0C3K1_ok : gf11R0C3K1.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (133/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R0C3P17_ok,gf11R0C3P18_ok⟩,⟨gf11R0C3P19_ok,gf11R0C3P20_ok⟩⟩,⟨⟨gf11R0C3P21_ok,gf11R0C3P22_ok⟩,⟨gf11R0C3P23_ok,gf11R0C3P24_ok⟩⟩⟩,⟨⟨⟨gf11R0C3P25_ok,gf11R0C3P26_ok⟩,⟨gf11R0C3P27_ok,gf11R0C3P28_ok⟩⟩,⟨⟨gf11R0C3P29_ok,gf11R0C3P30_ok⟩,⟨gf11R0C3P31_ok,gf11R0C3P32_ok⟩⟩⟩⟩
#print axioms gf11R0C3K1_ok
end HTTrees.SpectralCert
