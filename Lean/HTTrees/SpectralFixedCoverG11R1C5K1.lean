module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C5P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P19_ok :
    gf11R1C5P19.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P20_ok :
    gf11R1C5P20.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P21_ok :
    gf11R1C5P21.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P22_ok :
    gf11R1C5P22.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P23_ok :
    gf11R1C5P23.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P24_ok :
    gf11R1C5P24.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P25_ok :
    gf11R1C5P25.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P26_ok :
    gf11R1C5P26.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P27_ok :
    gf11R1C5P27.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P28_ok :
    gf11R1C5P28.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P29_ok :
    gf11R1C5P29.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P30_ok :
    gf11R1C5P30.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P31_ok :
    gf11R1C5P31.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P32_ok :
    gf11R1C5P32.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P33_ok :
    gf11R1C5P33.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C5P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C5P34_ok :
    gf11R1C5P34.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 1) (23/50) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C5K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R1C5P19 gf11R1C5P20) (.split 1 gf11R1C5P21 gf11R1C5P22)) (.split 0 (.split 1 gf11R1C5P23 gf11R1C5P24) (.split 1 gf11R1C5P25 gf11R1C5P26))) (.split 1 (.split 0 (.split 1 gf11R1C5P27 gf11R1C5P28) (.split 1 gf11R1C5P29 gf11R1C5P30)) (.split 0 (.split 1 gf11R1C5P31 gf11R1C5P32) (.split 1 gf11R1C5P33 gf11R1C5P34))))
theorem gf11R1C5K1_ok : gf11R1C5K1.valid (fun B w=>(gf11Checker (dualRow 1) (23/50) (17/25)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R1C5P19_ok,gf11R1C5P20_ok⟩,⟨gf11R1C5P21_ok,gf11R1C5P22_ok⟩⟩,⟨⟨gf11R1C5P23_ok,gf11R1C5P24_ok⟩,⟨gf11R1C5P25_ok,gf11R1C5P26_ok⟩⟩⟩,⟨⟨⟨gf11R1C5P27_ok,gf11R1C5P28_ok⟩,⟨gf11R1C5P29_ok,gf11R1C5P30_ok⟩⟩,⟨⟨gf11R1C5P31_ok,gf11R1C5P32_ok⟩,⟨gf11R1C5P33_ok,gf11R1C5P34_ok⟩⟩⟩⟩
#print axioms gf11R1C5K1_ok
end HTTrees.SpectralCert
