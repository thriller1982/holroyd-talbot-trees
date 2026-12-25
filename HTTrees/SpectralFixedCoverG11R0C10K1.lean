module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C10P20 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C10P20_ok :
    gf11R0C10P20.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P21 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C10P21_ok :
    gf11R0C10P21.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P22 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C10P22_ok :
    gf11R0C10P22.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(59203/160000)),((417/160),(1679/640)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P23_ok :
    gf11R0C10P23.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(59203/160000)),((1679/640),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P24_ok :
    gf11R0C10P24.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((59203/160000),(148649/400000)),((417/160),(1679/640)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P25_ok :
    gf11R0C10P25.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((59203/160000),(148649/400000)),((1679/640),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P26_ok :
    gf11R0C10P26.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(59203/160000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P27_ok :
    gf11R0C10P27.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((59203/160000),(148649/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P28 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C10P28_ok :
    gf11R0C10P28.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(823/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P29 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C10P29_ok :
    gf11R0C10P29.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((148649/400000),(298581/800000)),((823/320),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P30_ok :
    gf11R0C10P30.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((298581/800000),(37483/100000)),((823/320),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P31_ok :
    gf11R0C10P31.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((148649/400000),(298581/800000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P32_ok :
    gf11R0C10P32.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((298581/800000),(37483/100000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P33_ok :
    gf11R0C10P33.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C10K1 : Cover (Fin 3) Bool := (.split 1 gf11R0C10P20 (.split 0 (.split 1 gf11R0C10P21 (.split 1 (.split 0 (.split 1 gf11R0C10P22 gf11R0C10P23) (.split 1 gf11R0C10P24 gf11R0C10P25)) (.split 0 gf11R0C10P26 gf11R0C10P27))) (.split 1 (.split 1 gf11R0C10P28 (.split 0 gf11R0C10P29 gf11R0C10P30)) (.split 1 (.split 0 gf11R0C10P31 gf11R0C10P32) gf11R0C10P33))))
theorem gf11R0C10K1_ok : gf11R0C10K1.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := ⟨gf11R0C10P20_ok,⟨⟨gf11R0C10P21_ok,⟨⟨⟨gf11R0C10P22_ok,gf11R0C10P23_ok⟩,⟨gf11R0C10P24_ok,gf11R0C10P25_ok⟩⟩,⟨gf11R0C10P26_ok,gf11R0C10P27_ok⟩⟩⟩,⟨⟨gf11R0C10P28_ok,⟨gf11R0C10P29_ok,gf11R0C10P30_ok⟩⟩,⟨⟨gf11R0C10P31_ok,gf11R0C10P32_ok⟩,gf11R0C10P33_ok⟩⟩⟩⟩
#print axioms gf11R0C10K1_ok
end HTTrees.SpectralCert
