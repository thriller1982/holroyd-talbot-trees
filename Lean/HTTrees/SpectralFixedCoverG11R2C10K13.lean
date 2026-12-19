module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P167 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P167_ok :
    gf11R2C10P167.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P168 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P168_ok :
    gf11R2C10P168.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P169 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P169_ok :
    gf11R2C10P169.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P170 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P170_ok :
    gf11R2C10P170.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P171 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P171_ok :
    gf11R2C10P171.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P172 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P172_ok :
    gf11R2C10P172.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P173 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P173_ok :
    gf11R2C10P173.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P174 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P174_ok :
    gf11R2C10P174.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P175 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P175_ok :
    gf11R2C10P175.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P176 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P176_ok :
    gf11R2C10P176.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P177 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P177_ok :
    gf11R2C10P177.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P178 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P178_ok :
    gf11R2C10P178.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K13 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 gf11R2C10P167 gf11R2C10P168) (.split 1 gf11R2C10P169 gf11R2C10P170)) (.split 1 (.split 1 (.split 0 gf11R2C10P171 gf11R2C10P172) gf11R2C10P173) (.split 1 gf11R2C10P174 gf11R2C10P175))) (.split 1 (.split 0 gf11R2C10P176 gf11R2C10P177) gf11R2C10P178))
theorem gf11R2C10K13_ok : gf11R2C10K13.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((rootG11.splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R2C10P167_ok,gf11R2C10P168_ok⟩,⟨gf11R2C10P169_ok,gf11R2C10P170_ok⟩⟩,⟨⟨⟨gf11R2C10P171_ok,gf11R2C10P172_ok⟩,gf11R2C10P173_ok⟩,⟨gf11R2C10P174_ok,gf11R2C10P175_ok⟩⟩⟩,⟨⟨gf11R2C10P176_ok,gf11R2C10P177_ok⟩,gf11R2C10P178_ok⟩⟩
#print axioms gf11R2C10K13_ok
end HTTrees.SpectralCert
