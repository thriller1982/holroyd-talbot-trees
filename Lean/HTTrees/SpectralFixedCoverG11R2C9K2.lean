module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C9P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P27_ok :
    gf11R2C9P27.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P28_ok :
    gf11R2C9P28.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P29_ok :
    gf11R2C9P29.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P30_ok :
    gf11R2C9P30.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P31_ok :
    gf11R2C9P31.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P32_ok :
    gf11R2C9P32.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P33_ok :
    gf11R2C9P33.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P34_ok :
    gf11R2C9P34.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P35_ok :
    gf11R2C9P35.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P36_ok :
    gf11R2C9P36.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P37_ok :
    gf11R2C9P37.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P38_ok :
    gf11R2C9P38.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P39_ok :
    gf11R2C9P39.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P40_ok :
    gf11R2C9P40.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P41_ok :
    gf11R2C9P41.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P42_ok :
    gf11R2C9P42.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C9K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R2C9P27 gf11R2C9P28) (.split 1 gf11R2C9P29 gf11R2C9P30)) (.split 0 (.split 1 gf11R2C9P31 gf11R2C9P32) (.split 1 gf11R2C9P33 gf11R2C9P34))) (.split 1 (.split 0 (.split 1 gf11R2C9P35 gf11R2C9P36) (.split 1 gf11R2C9P37 gf11R2C9P38)) (.split 0 (.split 1 gf11R2C9P39 gf11R2C9P40) (.split 1 gf11R2C9P41 gf11R2C9P42))))
theorem gf11R2C9K2_ok : gf11R2C9K2.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R2C9P27_ok,gf11R2C9P28_ok⟩,⟨gf11R2C9P29_ok,gf11R2C9P30_ok⟩⟩,⟨⟨gf11R2C9P31_ok,gf11R2C9P32_ok⟩,⟨gf11R2C9P33_ok,gf11R2C9P34_ok⟩⟩⟩,⟨⟨⟨gf11R2C9P35_ok,gf11R2C9P36_ok⟩,⟨gf11R2C9P37_ok,gf11R2C9P38_ok⟩⟩,⟨⟨gf11R2C9P39_ok,gf11R2C9P40_ok⟩,⟨gf11R2C9P41_ok,gf11R2C9P42_ok⟩⟩⟩⟩
#print axioms gf11R2C9K2_ok
end HTTrees.SpectralCert
