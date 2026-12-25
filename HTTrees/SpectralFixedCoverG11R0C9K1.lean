module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C9P15 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C9P15_ok :
    gf11R0C9P15.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P16_ok :
    gf11R0C9P16.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P17_ok :
    gf11R0C9P17.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P18 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C9P18_ok :
    gf11R0C9P18.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P19_ok :
    gf11R0C9P19.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P20_ok :
    gf11R0C9P20.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P21_ok :
    gf11R0C9P21.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P22_ok :
    gf11R0C9P22.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P23_ok :
    gf11R0C9P23.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P24_ok :
    gf11R0C9P24.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P25_ok :
    gf11R0C9P25.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C9P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C9P26_ok :
    gf11R0C9P26.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (141/200)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C9K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C9P15 (.split 1 gf11R0C9P16 gf11R0C9P17)) (.split 1 (.split 1 gf11R0C9P18 gf11R0C9P19) (.split 1 gf11R0C9P20 gf11R0C9P21))) (.split 0 (.split 1 (.split 1 gf11R0C9P22 gf11R0C9P23) gf11R0C9P24) (.split 1 gf11R0C9P25 gf11R0C9P26)))
theorem gf11R0C9K1_ok : gf11R0C9K1.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (141/200)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R0C9P15_ok,⟨gf11R0C9P16_ok,gf11R0C9P17_ok⟩⟩,⟨⟨gf11R0C9P18_ok,gf11R0C9P19_ok⟩,⟨gf11R0C9P20_ok,gf11R0C9P21_ok⟩⟩⟩,⟨⟨⟨gf11R0C9P22_ok,gf11R0C9P23_ok⟩,gf11R0C9P24_ok⟩,⟨gf11R0C9P25_ok,gf11R0C9P26_ok⟩⟩⟩
#print axioms gf11R0C9K1_ok
end HTTrees.SpectralCert
