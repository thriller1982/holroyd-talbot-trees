module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P105 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P105_ok :
    gf11R1C0P105.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P106 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P106_ok :
    gf11R1C0P106.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((129/40),(527/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P107 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P107_ok :
    gf11R1C0P107.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((527/160),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K9 : Cover (Fin 3) Bool := (.split 0 gf11R1C0P105 (.split 1 gf11R1C0P106 gf11R1C0P107))
theorem gf11R1C0K9_ok : gf11R1C0K9.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := ⟨gf11R1C0P105_ok,⟨gf11R1C0P106_ok,gf11R1C0P107_ok⟩⟩
#print axioms gf11R1C0K9_ok
end HTTrees.SpectralCert
