module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P62_ok :
    gf11R1C10P62.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(146083/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P63_ok :
    gf11R1C10P63.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P64_ok :
    gf11R1C10P64.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P65_ok :
    gf11R1C10P65.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P66_ok :
    gf11R1C10P66.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K5 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R1C10P62 gf11R1C10P63) gf11R1C10P64) (.split 1 gf11R1C10P65 gf11R1C10P66))
theorem gf11R1C10K5_ok : gf11R1C10K5.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := ⟨⟨⟨gf11R1C10P62_ok,gf11R1C10P63_ok⟩,gf11R1C10P64_ok⟩,⟨gf11R1C10P65_ok,gf11R1C10P66_ok⟩⟩
#print axioms gf11R1C10K5_ok
end HTTrees.SpectralCert
