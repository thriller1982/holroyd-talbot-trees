module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P101 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P101_ok :
    gf11R0C8P101.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P102 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P102_ok :
    gf11R0C8P102.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P103 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P103_ok :
    gf11R0C8P103.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P104 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P104_ok :
    gf11R0C8P104.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P105 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P105_ok :
    gf11R0C8P105.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P106 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P106_ok :
    gf11R0C8P106.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P107 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P107_ok :
    gf11R0C8P107.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P108 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P108_ok :
    gf11R0C8P108.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P109 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P109_ok :
    gf11R0C8P109.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P110 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P110_ok :
    gf11R0C8P110.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P111 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P111_ok :
    gf11R0C8P111.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P112 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P112_ok :
    gf11R0C8P112.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P113 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P113_ok :
    gf11R0C8P113.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P114 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P114_ok :
    gf11R0C8P114.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P115 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P115_ok :
    gf11R0C8P115.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P116_ok :
    gf11R0C8P116.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P117 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P117_ok :
    gf11R0C8P117.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P118 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P118_ok :
    gf11R0C8P118.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K6 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 gf11R0C8P101 gf11R0C8P102) gf11R0C8P103) (.split 1 (.split 0 (.split 1 gf11R0C8P104 gf11R0C8P105) (.split 1 gf11R0C8P106 gf11R0C8P107)) (.split 0 gf11R0C8P108 (.split 1 gf11R0C8P109 gf11R0C8P110)))) (.split 0 (.split 1 gf11R0C8P111 gf11R0C8P112) (.split 1 (.split 0 gf11R0C8P113 gf11R0C8P114) gf11R0C8P115))) (.split 1 (.split 0 gf11R0C8P116 gf11R0C8P117) gf11R0C8P118))
theorem gf11R0C8K6_ok : gf11R0C8K6.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((rootG11.splitHi 1).splitHi 0) := ⟨⟨⟨⟨⟨gf11R0C8P101_ok,gf11R0C8P102_ok⟩,gf11R0C8P103_ok⟩,⟨⟨⟨gf11R0C8P104_ok,gf11R0C8P105_ok⟩,⟨gf11R0C8P106_ok,gf11R0C8P107_ok⟩⟩,⟨gf11R0C8P108_ok,⟨gf11R0C8P109_ok,gf11R0C8P110_ok⟩⟩⟩⟩,⟨⟨gf11R0C8P111_ok,gf11R0C8P112_ok⟩,⟨⟨gf11R0C8P113_ok,gf11R0C8P114_ok⟩,gf11R0C8P115_ok⟩⟩⟩,⟨⟨gf11R0C8P116_ok,gf11R0C8P117_ok⟩,gf11R0C8P118_ok⟩⟩
#print axioms gf11R0C8K6_ok
end HTTrees.SpectralCert
