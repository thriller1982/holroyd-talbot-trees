module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P397 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P397_ok :
    gf11R0C0P397.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((269/80),(1087/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P398 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P398_ok :
    gf11R0C0P398.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((269/80),(1087/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P399 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P399_ok :
    gf11R0C0P399.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1087/320),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P400 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P400_ok :
    gf11R0C0P400.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((1087/320),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P401 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P401_ok :
    gf11R0C0P401.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P402 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P402_ok :
    gf11R0C0P402.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P403 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P403_ok :
    gf11R0C0P403.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P404 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P404_ok :
    gf11R0C0P404.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(1109/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P405 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P405_ok :
    gf11R0C0P405.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((1109/320),(7/2)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P406 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P406_ok :
    gf11R0C0P406.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P407 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P407_ok :
    gf11R0C0P407.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P408 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P408_ok :
    gf11R0C0P408.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P409 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P409_ok :
    gf11R0C0P409.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K30 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 2 (.split 0 (.split 2 (.split 1 (.split 0 gf11R0C0P397 gf11R0C0P398) (.split 0 gf11R0C0P399 gf11R0C0P400)) gf11R0C0P401) gf11R0C0P402) gf11R0C0P403) (.split 2 (.split 0 (.split 2 (.split 1 gf11R0C0P404 gf11R0C0P405) gf11R0C0P406) gf11R0C0P407) gf11R0C0P408)) gf11R0C0P409)
theorem gf11R0C0K30_ok : gf11R0C0K30.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2) := ⟨⟨⟨⟨⟨⟨⟨gf11R0C0P397_ok,gf11R0C0P398_ok⟩,⟨gf11R0C0P399_ok,gf11R0C0P400_ok⟩⟩,gf11R0C0P401_ok⟩,gf11R0C0P402_ok⟩,gf11R0C0P403_ok⟩,⟨⟨⟨⟨gf11R0C0P404_ok,gf11R0C0P405_ok⟩,gf11R0C0P406_ok⟩,gf11R0C0P407_ok⟩,gf11R0C0P408_ok⟩⟩,gf11R0C0P409_ok⟩
#print axioms gf11R0C0K30_ok
end HTTrees.SpectralCert
