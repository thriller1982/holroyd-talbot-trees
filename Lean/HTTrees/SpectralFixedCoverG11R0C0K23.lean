module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P299 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P299_ok :
    gf11R0C0P299.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((129/40),(1043/320)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P300 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P300_ok :
    gf11R0C0P300.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((129/40),(1043/320)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P301 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P301_ok :
    gf11R0C0P301.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((129/40),(1043/320)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P302 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P302_ok :
    gf11R0C0P302.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1043/320),(527/160)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P303 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P303_ok :
    gf11R0C0P303.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((1043/320),(527/160)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P304 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P304_ok :
    gf11R0C0P304.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((1043/320),(527/160)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P305 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P305_ok :
    gf11R0C0P305.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((129/40),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P306 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P306_ok :
    gf11R0C0P306.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((129/40),(527/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P307 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P307_ok :
    gf11R0C0P307.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P308 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P308_ok :
    gf11R0C0P308.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P309 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P309_ok :
    gf11R0C0P309.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((527/160),(213/64)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P310 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P310_ok :
    gf11R0C0P310.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((527/160),(213/64)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P311 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P311_ok :
    gf11R0C0P311.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((527/160),(213/64)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P312 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P312_ok :
    gf11R0C0P312.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((213/64),(269/80)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P313 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P313_ok :
    gf11R0C0P313.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((213/64),(269/80)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P314 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P314_ok :
    gf11R0C0P314.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((527/160),(269/80)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P315 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P315_ok :
    gf11R0C0P315.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((527/160),(269/80)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P316 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P316_ok :
    gf11R0C0P316.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P317 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P317_ok :
    gf11R0C0P317.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P318 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P318_ok :
    gf11R0C0P318.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K23 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 2 (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R0C0P299 (.split 0 gf11R0C0P300 gf11R0C0P301)) (.split 2 gf11R0C0P302 (.split 0 gf11R0C0P303 gf11R0C0P304))) gf11R0C0P305) gf11R0C0P306) gf11R0C0P307) gf11R0C0P308) (.split 2 (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R0C0P309 (.split 0 gf11R0C0P310 gf11R0C0P311)) (.split 2 gf11R0C0P312 gf11R0C0P313)) gf11R0C0P314) gf11R0C0P315) gf11R0C0P316) gf11R0C0P317)) gf11R0C0P318)
theorem gf11R0C0K23_ok : gf11R0C0K23.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := ⟨⟨⟨⟨⟨⟨⟨⟨gf11R0C0P299_ok,⟨gf11R0C0P300_ok,gf11R0C0P301_ok⟩⟩,⟨gf11R0C0P302_ok,⟨gf11R0C0P303_ok,gf11R0C0P304_ok⟩⟩⟩,gf11R0C0P305_ok⟩,gf11R0C0P306_ok⟩,gf11R0C0P307_ok⟩,gf11R0C0P308_ok⟩,⟨⟨⟨⟨⟨⟨gf11R0C0P309_ok,⟨gf11R0C0P310_ok,gf11R0C0P311_ok⟩⟩,⟨gf11R0C0P312_ok,gf11R0C0P313_ok⟩⟩,gf11R0C0P314_ok⟩,gf11R0C0P315_ok⟩,gf11R0C0P316_ok⟩,gf11R0C0P317_ok⟩⟩,gf11R0C0P318_ok⟩
#print axioms gf11R0C0K23_ok
end HTTrees.SpectralCert
