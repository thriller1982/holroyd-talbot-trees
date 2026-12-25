module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C5P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P36_ok :
    gf11R2C5P36.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P37_ok :
    gf11R2C5P37.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P38_ok :
    gf11R2C5P38.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P39_ok :
    gf11R2C5P39.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P40_ok :
    gf11R2C5P40.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P41_ok :
    gf11R2C5P41.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P42_ok :
    gf11R2C5P42.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P43_ok :
    gf11R2C5P43.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P44_ok :
    gf11R2C5P44.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P45_ok :
    gf11R2C5P45.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P46_ok :
    gf11R2C5P46.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P47_ok :
    gf11R2C5P47.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P48_ok :
    gf11R2C5P48.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P49_ok :
    gf11R2C5P49.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P50_ok :
    gf11R2C5P50.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P51_ok :
    gf11R2C5P51.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P52_ok :
    gf11R2C5P52.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P53_ok :
    gf11R2C5P53.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C5P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C5P54_ok :
    gf11R2C5P54.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (23/50) (17/25)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C5K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C5P36 gf11R2C5P37) (.split 1 gf11R2C5P38 gf11R2C5P39)) (.split 0 gf11R2C5P40 gf11R2C5P41)) (.split 1 gf11R2C5P42 gf11R2C5P43)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C5P44 gf11R2C5P45) (.split 1 gf11R2C5P46 gf11R2C5P47)) (.split 0 (.split 1 gf11R2C5P48 gf11R2C5P49) (.split 1 gf11R2C5P50 gf11R2C5P51))) (.split 1 (.split 0 gf11R2C5P52 gf11R2C5P53) gf11R2C5P54)))
theorem gf11R2C5K2_ok : gf11R2C5K2.valid (fun B w=>(gf11Checker (dualRow 2) (23/50) (17/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R2C5P36_ok,gf11R2C5P37_ok⟩,⟨gf11R2C5P38_ok,gf11R2C5P39_ok⟩⟩,⟨gf11R2C5P40_ok,gf11R2C5P41_ok⟩⟩,⟨gf11R2C5P42_ok,gf11R2C5P43_ok⟩⟩,⟨⟨⟨⟨gf11R2C5P44_ok,gf11R2C5P45_ok⟩,⟨gf11R2C5P46_ok,gf11R2C5P47_ok⟩⟩,⟨⟨gf11R2C5P48_ok,gf11R2C5P49_ok⟩,⟨gf11R2C5P50_ok,gf11R2C5P51_ok⟩⟩⟩,⟨⟨gf11R2C5P52_ok,gf11R2C5P53_ok⟩,gf11R2C5P54_ok⟩⟩⟩
#print axioms gf11R2C5K2_ok
end HTTrees.SpectralCert
