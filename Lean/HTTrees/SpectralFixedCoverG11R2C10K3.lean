module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P51 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P51_ok :
    gf11R2C10P51.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((107/40),(1723/640)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P52_ok :
    gf11R2C10P52.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((1723/640),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P53_ok :
    gf11R2C10P53.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((107/40),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P54 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C10P54_ok :
    gf11R2C10P54.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((583049/1600000),(146083/400000)),((107/40),(1723/640)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P55_ok :
    gf11R2C10P55.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((583049/1600000),(146083/400000)),((1723/640),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P56_ok :
    gf11R2C10P56.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((583049/1600000),(146083/400000)),((107/40),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P57_ok :
    gf11R2C10P57.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((867/320),(439/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P58_ok :
    gf11R2C10P58.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((867/320),(439/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P59_ok :
    gf11R2C10P59.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((583049/1600000),(146083/400000)),((867/320),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K3 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 2 (.split 1 gf11R2C10P51 gf11R2C10P52) gf11R2C10P53) (.split 2 (.split 1 gf11R2C10P54 gf11R2C10P55) gf11R2C10P56)) (.split 0 (.split 2 gf11R2C10P57 gf11R2C10P58) gf11R2C10P59))
theorem gf11R2C10K3_ok : gf11R2C10K3.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := ⟨⟨⟨⟨gf11R2C10P51_ok,gf11R2C10P52_ok⟩,gf11R2C10P53_ok⟩,⟨⟨gf11R2C10P54_ok,gf11R2C10P55_ok⟩,gf11R2C10P56_ok⟩⟩,⟨⟨gf11R2C10P57_ok,gf11R2C10P58_ok⟩,gf11R2C10P59_ok⟩⟩
#print axioms gf11R2C10K3_ok
end HTTrees.SpectralCert
