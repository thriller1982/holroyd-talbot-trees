module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P244 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P244_ok :
    gf11R0C0P244.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P245 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P245_ok :
    gf11R0C0P245.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((527/160),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P246 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P246_ok :
    gf11R0C0P246.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((527/160),(213/64)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P247 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P247_ok :
    gf11R0C0P247.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((213/64),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P248 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P248_ok :
    gf11R0C0P248.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((527/160),(213/64)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P249 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P249_ok :
    gf11R0C0P249.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((213/64),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P250 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P250_ok :
    gf11R0C0P250.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((527/160),(213/64)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P251 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P251_ok :
    gf11R0C0P251.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((527/160),(213/64)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P252 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P252_ok :
    gf11R0C0P252.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((213/64),(269/80)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P253 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P253_ok :
    gf11R0C0P253.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((213/64),(269/80)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P254 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P254_ok :
    gf11R0C0P254.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((527/160),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K19 : Cover (Fin 3) Bool := (.split 2 gf11R0C0P244 (.split 0 (.split 2 gf11R0C0P245 (.split 1 gf11R0C0P246 gf11R0C0P247)) (.split 2 (.split 1 gf11R0C0P248 gf11R0C0P249) (.split 0 (.split 1 (.split 2 gf11R0C0P250 gf11R0C0P251) (.split 2 gf11R0C0P252 gf11R0C0P253)) gf11R0C0P254))))
theorem gf11R0C0K19_ok : gf11R0C0K19.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1) := ⟨gf11R0C0P244_ok,⟨⟨gf11R0C0P245_ok,⟨gf11R0C0P246_ok,gf11R0C0P247_ok⟩⟩,⟨⟨gf11R0C0P248_ok,gf11R0C0P249_ok⟩,⟨⟨⟨gf11R0C0P250_ok,gf11R0C0P251_ok⟩,⟨gf11R0C0P252_ok,gf11R0C0P253_ok⟩⟩,gf11R0C0P254_ok⟩⟩⟩⟩
#print axioms gf11R0C0K19_ok
end HTTrees.SpectralCert
