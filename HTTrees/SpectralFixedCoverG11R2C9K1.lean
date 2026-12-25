module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C9P18 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C9P18_ok :
    gf11R2C9P18.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P19_ok :
    gf11R2C9P19.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P20_ok :
    gf11R2C9P20.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P21_ok :
    gf11R2C9P21.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P22_ok :
    gf11R2C9P22.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P23_ok :
    gf11R2C9P23.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P24_ok :
    gf11R2C9P24.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P25_ok :
    gf11R2C9P25.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C9P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C9P26_ok :
    gf11R2C9P26.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C9K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R2C9P18 (.split 0 gf11R2C9P19 gf11R2C9P20)) (.split 1 gf11R2C9P21 gf11R2C9P22)) (.split 0 (.split 1 gf11R2C9P23 gf11R2C9P24) (.split 1 gf11R2C9P25 gf11R2C9P26)))
theorem gf11R2C9K1_ok : gf11R2C9K1.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (141/200)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R2C9P18_ok,⟨gf11R2C9P19_ok,gf11R2C9P20_ok⟩⟩,⟨gf11R2C9P21_ok,gf11R2C9P22_ok⟩⟩,⟨⟨gf11R2C9P23_ok,gf11R2C9P24_ok⟩,⟨gf11R2C9P25_ok,gf11R2C9P26_ok⟩⟩⟩
#print axioms gf11R2C9K1_ok
end HTTrees.SpectralCert
