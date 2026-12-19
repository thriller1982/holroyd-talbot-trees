module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C10P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P57_ok :
    gf11R0C10P57.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P58_ok :
    gf11R0C10P58.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P59_ok :
    gf11R0C10P59.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P60_ok :
    gf11R0C10P60.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C10K3 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R0C10P57 gf11R0C10P58) (.split 0 gf11R0C10P59 gf11R0C10P60))
theorem gf11R0C10K3_ok : gf11R0C10K3.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := ⟨⟨gf11R0C10P57_ok,gf11R0C10P58_ok⟩,⟨gf11R0C10P59_ok,gf11R0C10P60_ok⟩⟩
#print axioms gf11R0C10K3_ok
end HTTrees.SpectralCert
