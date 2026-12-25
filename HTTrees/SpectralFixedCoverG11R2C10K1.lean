module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P24 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P24_ok :
    gf11R2C10P24.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((107/40),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P25 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P25_ok :
    gf11R2C10P25.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((107/40),(1723/640)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P26 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P26_ok :
    gf11R2C10P26.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((107/40),(687/256)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P27_ok :
    gf11R2C10P27.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((687/256),(1723/640)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P28_ok :
    gf11R2C10P28.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1159683/3200000),(580483/1600000)),((107/40),(1723/640)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P29 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P29_ok :
    gf11R2C10P29.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((1723/640),(3457/1280)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P30_ok :
    gf11R2C10P30.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((3457/1280),(867/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P31_ok :
    gf11R2C10P31.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1159683/3200000),(580483/1600000)),((1723/640),(867/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P32_ok :
    gf11R2C10P32.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((1723/640),(867/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P33 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P33_ok :
    gf11R2C10P33.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P34 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P34_ok :
    gf11R2C10P34.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(1723/640)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P35_ok :
    gf11R2C10P35.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(1723/640)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P36_ok :
    gf11R2C10P36.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((1723/640),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K1 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R2C10P24 (.split 1 (.split 2 gf11R2C10P25 (.split 0 (.split 1 gf11R2C10P26 gf11R2C10P27) gf11R2C10P28)) (.split 2 (.split 0 (.split 1 gf11R2C10P29 gf11R2C10P30) gf11R2C10P31) gf11R2C10P32))) (.split 2 gf11R2C10P33 (.split 1 (.split 2 gf11R2C10P34 gf11R2C10P35) gf11R2C10P36)))
theorem gf11R2C10K1_ok : gf11R2C10K1.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := ⟨⟨gf11R2C10P24_ok,⟨⟨gf11R2C10P25_ok,⟨⟨gf11R2C10P26_ok,gf11R2C10P27_ok⟩,gf11R2C10P28_ok⟩⟩,⟨⟨⟨gf11R2C10P29_ok,gf11R2C10P30_ok⟩,gf11R2C10P31_ok⟩,gf11R2C10P32_ok⟩⟩⟩,⟨gf11R2C10P33_ok,⟨⟨gf11R2C10P34_ok,gf11R2C10P35_ok⟩,gf11R2C10P36_ok⟩⟩⟩
#print axioms gf11R2C10K1_ok
end HTTrees.SpectralCert
