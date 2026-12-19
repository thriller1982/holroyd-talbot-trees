module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P32_ok :
    gf11R0C4P32.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P33_ok :
    gf11R0C4P33.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P34_ok :
    gf11R0C4P34.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P35_ok :
    gf11R0C4P35.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P36_ok :
    gf11R0C4P36.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P37_ok :
    gf11R0C4P37.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P38_ok :
    gf11R0C4P38.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P39_ok :
    gf11R0C4P39.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P40_ok :
    gf11R0C4P40.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P41_ok :
    gf11R0C4P41.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P42_ok :
    gf11R0C4P42.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P43_ok :
    gf11R0C4P43.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R0C4P32 gf11R0C4P33) gf11R0C4P34) (.split 1 (.split 0 gf11R0C4P35 gf11R0C4P36) (.split 0 gf11R0C4P37 gf11R0C4P38))) (.split 0 (.split 1 gf11R0C4P39 gf11R0C4P40) (.split 1 (.split 0 gf11R0C4P41 gf11R0C4P42) gf11R0C4P43)))
theorem gf11R0C4K2_ok : gf11R0C4K2.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R0C4P32_ok,gf11R0C4P33_ok⟩,gf11R0C4P34_ok⟩,⟨⟨gf11R0C4P35_ok,gf11R0C4P36_ok⟩,⟨gf11R0C4P37_ok,gf11R0C4P38_ok⟩⟩⟩,⟨⟨gf11R0C4P39_ok,gf11R0C4P40_ok⟩,⟨⟨gf11R0C4P41_ok,gf11R0C4P42_ok⟩,gf11R0C4P43_ok⟩⟩⟩
#print axioms gf11R0C4K2_ok
end HTTrees.SpectralCert
