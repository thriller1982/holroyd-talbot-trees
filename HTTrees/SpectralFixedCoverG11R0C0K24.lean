module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P319 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P319_ok :
    gf11R0C0P319.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P320 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P320_ok :
    gf11R0C0P320.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P321 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P321_ok :
    gf11R0C0P321.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((549/160),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K24 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R0C0P319 gf11R0C0P320) gf11R0C0P321)
theorem gf11R0C0K24_ok : gf11R0C0K24.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := ⟨⟨gf11R0C0P319_ok,gf11R0C0P320_ok⟩,gf11R0C0P321_ok⟩
#print axioms gf11R0C0K24_ok
end HTTrees.SpectralCert
