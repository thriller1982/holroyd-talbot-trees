module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P93 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P93_ok :
    gf11R0C8P93.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P94 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P94_ok :
    gf11R0C8P94.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P95 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P95_ok :
    gf11R0C8P95.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P96 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P96_ok :
    gf11R0C8P96.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P97 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P97_ok :
    gf11R0C8P97.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P98 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P98_ok :
    gf11R0C8P98.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P99 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P99_ok :
    gf11R0C8P99.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P100 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P100_ok :
    gf11R0C8P100.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K5 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 gf11R0C8P93 gf11R0C8P94) (.split 1 gf11R0C8P95 gf11R0C8P96)) (.split 0 gf11R0C8P97 gf11R0C8P98)) (.split 1 gf11R0C8P99 gf11R0C8P100))
theorem gf11R0C8K5_ok : gf11R0C8K5.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((rootG11.splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R0C8P93_ok,gf11R0C8P94_ok⟩,⟨gf11R0C8P95_ok,gf11R0C8P96_ok⟩⟩,⟨gf11R0C8P97_ok,gf11R0C8P98_ok⟩⟩,⟨gf11R0C8P99_ok,gf11R0C8P100_ok⟩⟩
#print axioms gf11R0C8K5_ok
end HTTrees.SpectralCert
