module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P41_ok :
    gf11R0C8P41.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P42_ok :
    gf11R0C8P42.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P43_ok :
    gf11R0C8P43.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P44_ok :
    gf11R0C8P44.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P45_ok :
    gf11R0C8P45.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P46_ok :
    gf11R0C8P46.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P47_ok :
    gf11R0C8P47.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P48_ok :
    gf11R0C8P48.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P49_ok :
    gf11R0C8P49.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P50_ok :
    gf11R0C8P50.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P51_ok :
    gf11R0C8P51.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P52_ok :
    gf11R0C8P52.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P53_ok :
    gf11R0C8P53.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R0C8P41 gf11R0C8P42) (.split 1 gf11R0C8P43 gf11R0C8P44)) (.split 1 (.split 1 gf11R0C8P45 gf11R0C8P46) (.split 0 gf11R0C8P47 gf11R0C8P48))) (.split 0 (.split 1 gf11R0C8P49 gf11R0C8P50) (.split 1 (.split 0 gf11R0C8P51 gf11R0C8P52) gf11R0C8P53)))
theorem gf11R0C8K2_ok : gf11R0C8K2.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R0C8P41_ok,gf11R0C8P42_ok⟩,⟨gf11R0C8P43_ok,gf11R0C8P44_ok⟩⟩,⟨⟨gf11R0C8P45_ok,gf11R0C8P46_ok⟩,⟨gf11R0C8P47_ok,gf11R0C8P48_ok⟩⟩⟩,⟨⟨gf11R0C8P49_ok,gf11R0C8P50_ok⟩,⟨⟨gf11R0C8P51_ok,gf11R0C8P52_ok⟩,gf11R0C8P53_ok⟩⟩⟩
#print axioms gf11R0C8K2_ok
end HTTrees.SpectralCert
