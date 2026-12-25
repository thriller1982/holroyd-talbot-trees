module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P128 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P128_ok :
    gf11R0C0P128.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P129 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P129_ok :
    gf11R0C0P129.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((101/32),(129/40)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P130 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P130_ok :
    gf11R0C0P130.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((101/32),(1021/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P131 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P131_ok :
    gf11R0C0P131.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((1021/320),(129/40)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P132 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P132_ok :
    gf11R0C0P132.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((101/32),(1021/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P133 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P133_ok :
    gf11R0C0P133.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((1021/320),(129/40)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P134 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P134_ok :
    gf11R0C0P134.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((101/32),(1021/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P135 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P135_ok :
    gf11R0C0P135.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((101/32),(1021/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P136 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P136_ok :
    gf11R0C0P136.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((1021/320),(129/40)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P137 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P137_ok :
    gf11R0C0P137.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((1021/320),(129/40)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P138 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P138_ok :
    gf11R0C0P138.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((1021/320),(129/40)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K10 : Cover (Fin 3) Bool := (.split 2 gf11R0C0P128 (.split 0 (.split 2 gf11R0C0P129 (.split 1 gf11R0C0P130 gf11R0C0P131)) (.split 2 (.split 1 gf11R0C0P132 gf11R0C0P133) (.split 1 (.split 0 gf11R0C0P134 gf11R0C0P135) (.split 0 (.split 2 gf11R0C0P136 gf11R0C0P137) gf11R0C0P138)))))
theorem gf11R0C0K10_ok : gf11R0C0K10.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := ⟨gf11R0C0P128_ok,⟨⟨gf11R0C0P129_ok,⟨gf11R0C0P130_ok,gf11R0C0P131_ok⟩⟩,⟨⟨gf11R0C0P132_ok,gf11R0C0P133_ok⟩,⟨⟨gf11R0C0P134_ok,gf11R0C0P135_ok⟩,⟨⟨gf11R0C0P136_ok,gf11R0C0P137_ok⟩,gf11R0C0P138_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C0K10_ok
end HTTrees.SpectralCert
