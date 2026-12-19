module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C1P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P32_ok :
    gf11R2C1P32.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P33_ok :
    gf11R2C1P33.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P34_ok :
    gf11R2C1P34.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P35_ok :
    gf11R2C1P35.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P36_ok :
    gf11R2C1P36.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P37_ok :
    gf11R2C1P37.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P38_ok :
    gf11R2C1P38.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P39_ok :
    gf11R2C1P39.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P40_ok :
    gf11R2C1P40.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P41_ok :
    gf11R2C1P41.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P42_ok :
    gf11R2C1P42.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P43_ok :
    gf11R2C1P43.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P44_ok :
    gf11R2C1P44.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P45_ok :
    gf11R2C1P45.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P46_ok :
    gf11R2C1P46.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P47_ok :
    gf11R2C1P47.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P48_ok :
    gf11R2C1P48.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P49_ok :
    gf11R2C1P49.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P50_ok :
    gf11R2C1P50.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P51_ok :
    gf11R2C1P51.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P52_ok :
    gf11R2C1P52.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P53_ok :
    gf11R2C1P53.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C1P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C1P54_ok :
    gf11R2C1P54.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (11/25) (131/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C1K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C1P32 gf11R2C1P33) (.split 1 gf11R2C1P34 gf11R2C1P35)) (.split 0 gf11R2C1P36 gf11R2C1P37)) (.split 1 (.split 0 gf11R2C1P38 gf11R2C1P39) gf11R2C1P40)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C1P41 gf11R2C1P42) (.split 1 (.split 0 gf11R2C1P43 gf11R2C1P44) gf11R2C1P45)) (.split 0 (.split 1 gf11R2C1P46 gf11R2C1P47) (.split 1 gf11R2C1P48 gf11R2C1P49))) (.split 1 (.split 0 gf11R2C1P50 (.split 1 gf11R2C1P51 gf11R2C1P52)) (.split 0 gf11R2C1P53 gf11R2C1P54))))
theorem gf11R2C1K2_ok : gf11R2C1K2.valid (fun B w=>(gf11Checker (dualRow 2) (11/25) (131/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R2C1P32_ok,gf11R2C1P33_ok⟩,⟨gf11R2C1P34_ok,gf11R2C1P35_ok⟩⟩,⟨gf11R2C1P36_ok,gf11R2C1P37_ok⟩⟩,⟨⟨gf11R2C1P38_ok,gf11R2C1P39_ok⟩,gf11R2C1P40_ok⟩⟩,⟨⟨⟨⟨gf11R2C1P41_ok,gf11R2C1P42_ok⟩,⟨⟨gf11R2C1P43_ok,gf11R2C1P44_ok⟩,gf11R2C1P45_ok⟩⟩,⟨⟨gf11R2C1P46_ok,gf11R2C1P47_ok⟩,⟨gf11R2C1P48_ok,gf11R2C1P49_ok⟩⟩⟩,⟨⟨gf11R2C1P50_ok,⟨gf11R2C1P51_ok,gf11R2C1P52_ok⟩⟩,⟨gf11R2C1P53_ok,gf11R2C1P54_ok⟩⟩⟩⟩
#print axioms gf11R2C1K2_ok
end HTTrees.SpectralCert
