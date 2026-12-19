module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C9P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P43_ok :
    gf11R2C9P43.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P44_ok :
    gf11R2C9P44.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P45_ok :
    gf11R2C9P45.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P46_ok :
    gf11R2C9P46.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P47_ok :
    gf11R2C9P47.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P48_ok :
    gf11R2C9P48.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P49_ok :
    gf11R2C9P49.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P50_ok :
    gf11R2C9P50.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P51_ok :
    gf11R2C9P51.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P52_ok :
    gf11R2C9P52.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P53_ok :
    gf11R2C9P53.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P54_ok :
    gf11R2C9P54.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P55_ok :
    gf11R2C9P55.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P56_ok :
    gf11R2C9P56.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P57_ok :
    gf11R2C9P57.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P58_ok :
    gf11R2C9P58.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P59_ok :
    gf11R2C9P59.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P60_ok :
    gf11R2C9P60.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C9K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C9P43 gf11R2C9P44) (.split 1 gf11R2C9P45 gf11R2C9P46)) (.split 0 gf11R2C9P47 gf11R2C9P48)) (.split 1 gf11R2C9P49 gf11R2C9P50)) (.split 1 (.split 1 (.split 0 (.split 1 gf11R2C9P51 gf11R2C9P52) (.split 1 gf11R2C9P53 gf11R2C9P54)) (.split 0 gf11R2C9P55 (.split 1 gf11R2C9P56 gf11R2C9P57))) (.split 1 (.split 0 gf11R2C9P58 gf11R2C9P59) gf11R2C9P60)))
theorem gf11R2C9K3_ok : gf11R2C9K3.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R2C9P43_ok,gf11R2C9P44_ok⟩,⟨gf11R2C9P45_ok,gf11R2C9P46_ok⟩⟩,⟨gf11R2C9P47_ok,gf11R2C9P48_ok⟩⟩,⟨gf11R2C9P49_ok,gf11R2C9P50_ok⟩⟩,⟨⟨⟨⟨gf11R2C9P51_ok,gf11R2C9P52_ok⟩,⟨gf11R2C9P53_ok,gf11R2C9P54_ok⟩⟩,⟨gf11R2C9P55_ok,⟨gf11R2C9P56_ok,gf11R2C9P57_ok⟩⟩⟩,⟨⟨gf11R2C9P58_ok,gf11R2C9P59_ok⟩,gf11R2C9P60_ok⟩⟩⟩
#print axioms gf11R2C9K3_ok
end HTTrees.SpectralCert
