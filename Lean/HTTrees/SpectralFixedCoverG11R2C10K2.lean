module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P37 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P37_ok :
    gf11R2C10P37.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((867/320),(349/128)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P38 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P38_ok :
    gf11R2C10P38.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((867/320),(3479/1280)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P39_ok :
    gf11R2C10P39.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((3479/1280),(349/128)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P40_ok :
    gf11R2C10P40.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1159683/3200000),(580483/1600000)),((867/320),(349/128)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P41 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P41_ok :
    gf11R2C10P41.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((349/128),(3501/1280)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P42_ok :
    gf11R2C10P42.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((3501/1280),(439/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P43_ok :
    gf11R2C10P43.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1159683/3200000),(580483/1600000)),((349/128),(439/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P44_ok :
    gf11R2C10P44.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((349/128),(439/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P45_ok :
    gf11R2C10P45.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((867/320),(349/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P46_ok :
    gf11R2C10P46.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((349/128),(439/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P47 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P47_ok :
    gf11R2C10P47.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((867/320),(349/128)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P48_ok :
    gf11R2C10P48.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((867/320),(349/128)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P49_ok :
    gf11R2C10P49.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((349/128),(439/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P50_ok :
    gf11R2C10P50.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((867/320),(439/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K2 : Cover (Fin 3) Bool := (.split 0 (.split 2 (.split 1 (.split 2 gf11R2C10P37 (.split 0 (.split 1 gf11R2C10P38 gf11R2C10P39) gf11R2C10P40)) (.split 2 (.split 0 (.split 1 gf11R2C10P41 gf11R2C10P42) gf11R2C10P43) gf11R2C10P44)) (.split 1 gf11R2C10P45 gf11R2C10P46)) (.split 2 (.split 1 (.split 2 gf11R2C10P47 gf11R2C10P48) gf11R2C10P49) gf11R2C10P50))
theorem gf11R2C10K2_ok : gf11R2C10K2.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := ⟨⟨⟨⟨gf11R2C10P37_ok,⟨⟨gf11R2C10P38_ok,gf11R2C10P39_ok⟩,gf11R2C10P40_ok⟩⟩,⟨⟨⟨gf11R2C10P41_ok,gf11R2C10P42_ok⟩,gf11R2C10P43_ok⟩,gf11R2C10P44_ok⟩⟩,⟨gf11R2C10P45_ok,gf11R2C10P46_ok⟩⟩,⟨⟨⟨gf11R2C10P47_ok,gf11R2C10P48_ok⟩,gf11R2C10P49_ok⟩,gf11R2C10P50_ok⟩⟩
#print axioms gf11R2C10K2_ok
end HTTrees.SpectralCert
