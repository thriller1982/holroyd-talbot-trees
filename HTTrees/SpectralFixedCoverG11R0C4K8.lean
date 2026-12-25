module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P114 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P114_ok :
    gf11R0C4P114.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P115 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P115_ok :
    gf11R0C4P115.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P116_ok :
    gf11R0C4P116.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P117 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P117_ok :
    gf11R0C4P117.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P118 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P118_ok :
    gf11R0C4P118.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P119 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P119_ok :
    gf11R0C4P119.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P120 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P120_ok :
    gf11R0C4P120.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P121 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P121_ok :
    gf11R0C4P121.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K8 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 gf11R0C4P114 gf11R0C4P115) (.split 1 gf11R0C4P116 gf11R0C4P117)) (.split 0 gf11R0C4P118 gf11R0C4P119)) (.split 1 gf11R0C4P120 gf11R0C4P121))
theorem gf11R0C4K8_ok : gf11R0C4K8.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((rootG11.splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R0C4P114_ok,gf11R0C4P115_ok⟩,⟨gf11R0C4P116_ok,gf11R0C4P117_ok⟩⟩,⟨gf11R0C4P118_ok,gf11R0C4P119_ok⟩⟩,⟨gf11R0C4P120_ok,gf11R0C4P121_ok⟩⟩
#print axioms gf11R0C4K8_ok
end HTTrees.SpectralCert
