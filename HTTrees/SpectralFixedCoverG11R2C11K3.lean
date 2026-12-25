module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C11P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P45_ok :
    gf11R2C11P45.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P46_ok :
    gf11R2C11P46.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P47_ok :
    gf11R2C11P47.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P48_ok :
    gf11R2C11P48.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P49_ok :
    gf11R2C11P49.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P50_ok :
    gf11R2C11P50.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P51_ok :
    gf11R2C11P51.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P52_ok :
    gf11R2C11P52.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P53_ok :
    gf11R2C11P53.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P54_ok :
    gf11R2C11P54.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P55_ok :
    gf11R2C11P55.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P56_ok :
    gf11R2C11P56.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P57_ok :
    gf11R2C11P57.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P58_ok :
    gf11R2C11P58.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P59_ok :
    gf11R2C11P59.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P60_ok :
    gf11R2C11P60.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P61_ok :
    gf11R2C11P61.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C11P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C11P62_ok :
    gf11R2C11P62.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C11K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 (.split 0 gf11R2C11P45 gf11R2C11P46) gf11R2C11P47) (.split 1 (.split 0 gf11R2C11P48 gf11R2C11P49) gf11R2C11P50)) (.split 0 (.split 1 gf11R2C11P51 gf11R2C11P52) (.split 1 gf11R2C11P53 gf11R2C11P54))) (.split 1 (.split 0 (.split 1 gf11R2C11P55 gf11R2C11P56) (.split 1 gf11R2C11P57 gf11R2C11P58)) (.split 0 (.split 1 gf11R2C11P59 gf11R2C11P60) (.split 1 gf11R2C11P61 gf11R2C11P62))))
theorem gf11R2C11K3_ok : gf11R2C11K3.valid (fun B w=>(gf11Checker (dualRow 2) (489/1000) (18/25)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨⟨gf11R2C11P45_ok,gf11R2C11P46_ok⟩,gf11R2C11P47_ok⟩,⟨⟨gf11R2C11P48_ok,gf11R2C11P49_ok⟩,gf11R2C11P50_ok⟩⟩,⟨⟨gf11R2C11P51_ok,gf11R2C11P52_ok⟩,⟨gf11R2C11P53_ok,gf11R2C11P54_ok⟩⟩⟩,⟨⟨⟨gf11R2C11P55_ok,gf11R2C11P56_ok⟩,⟨gf11R2C11P57_ok,gf11R2C11P58_ok⟩⟩,⟨⟨gf11R2C11P59_ok,gf11R2C11P60_ok⟩,⟨gf11R2C11P61_ok,gf11R2C11P62_ok⟩⟩⟩⟩
#print axioms gf11R2C11K3_ok
end HTTrees.SpectralCert
