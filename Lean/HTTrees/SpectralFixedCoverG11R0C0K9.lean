module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P120 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P120_ok :
    gf11R0C0P120.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((247/80),(999/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P121 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P121_ok :
    gf11R0C0P121.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((247/80),(999/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P122 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P122_ok :
    gf11R0C0P122.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((247/80),(999/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P123 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P123_ok :
    gf11R0C0P123.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((999/320),(101/32)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P124 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P124_ok :
    gf11R0C0P124.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((999/320),(101/32)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P125 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P125_ok :
    gf11R0C0P125.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((999/320),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P126 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P126_ok :
    gf11R0C0P126.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P127 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P127_ok :
    gf11R0C0P127.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K9 : Cover (Fin 3) Bool := (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 gf11R0C0P120 gf11R0C0P121) gf11R0C0P122) (.split 0 (.split 2 gf11R0C0P123 gf11R0C0P124) gf11R0C0P125)) gf11R0C0P126) gf11R0C0P127)
theorem gf11R0C0K9_ok : gf11R0C0K9.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2) := ⟨⟨⟨⟨⟨gf11R0C0P120_ok,gf11R0C0P121_ok⟩,gf11R0C0P122_ok⟩,⟨⟨gf11R0C0P123_ok,gf11R0C0P124_ok⟩,gf11R0C0P125_ok⟩⟩,gf11R0C0P126_ok⟩,gf11R0C0P127_ok⟩
#print axioms gf11R0C0K9_ok
end HTTrees.SpectralCert
