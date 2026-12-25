module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P56_ok :
    gf11R1C10P56.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((439/160),(889/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P57_ok :
    gf11R1C10P57.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((889/320),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P58_ok :
    gf11R1C10P58.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K3 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R1C10P56 gf11R1C10P57) gf11R1C10P58)
theorem gf11R1C10K3_ok : gf11R1C10K3.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := ⟨⟨gf11R1C10P56_ok,gf11R1C10P57_ok⟩,gf11R1C10P58_ok⟩
#print axioms gf11R1C10K3_ok
end HTTrees.SpectralCert
