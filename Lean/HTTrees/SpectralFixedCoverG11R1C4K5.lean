module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C4P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P81_ok :
    gf11R1C4P81.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P82_ok :
    gf11R1C4P82.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P83_ok :
    gf11R1C4P83.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P84_ok :
    gf11R1C4P84.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P85_ok :
    gf11R1C4P85.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C4K5 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R1C4P81 gf11R1C4P82) (.split 1 (.split 0 gf11R1C4P83 gf11R1C4P84) gf11R1C4P85))
theorem gf11R1C4K5_ok : gf11R1C4K5.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((rootG11.splitHi 1).splitHi 1) := ⟨⟨gf11R1C4P81_ok,gf11R1C4P82_ok⟩,⟨⟨gf11R1C4P83_ok,gf11R1C4P84_ok⟩,gf11R1C4P85_ok⟩⟩
#print axioms gf11R1C4K5_ok
end HTTrees.SpectralCert
