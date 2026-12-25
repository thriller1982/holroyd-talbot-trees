module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P213 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P213_ok :
    gf11R1C0P213.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((129/40),(1043/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P214 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P214_ok :
    gf11R1C0P214.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((129/40),(1043/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P215 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P215_ok :
    gf11R1C0P215.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((129/40),(1043/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P216 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P216_ok :
    gf11R1C0P216.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1043/320),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P217 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P217_ok :
    gf11R1C0P217.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((1043/320),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P218 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P218_ok :
    gf11R1C0P218.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((1043/320),(527/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P219 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P219_ok :
    gf11R1C0P219.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P220 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P220_ok :
    gf11R1C0P220.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P221 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P221_ok :
    gf11R1C0P221.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P222 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P222_ok :
    gf11R1C0P222.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((527/160),(213/64)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P223 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P223_ok :
    gf11R1C0P223.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((213/64),(269/80)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P224 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P224_ok :
    gf11R1C0P224.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((213/64),(269/80)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P225 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P225_ok :
    gf11R1C0P225.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((213/64),(269/80)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P226 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P226_ok :
    gf11R1C0P226.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((527/160),(269/80)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P227 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P227_ok :
    gf11R1C0P227.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((527/160),(269/80)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P228 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P228_ok :
    gf11R1C0P228.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P229 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P229_ok :
    gf11R1C0P229.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P230 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P230_ok :
    gf11R1C0P230.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K16 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 gf11R1C0P213 gf11R1C0P214) gf11R1C0P215) (.split 2 (.split 0 gf11R1C0P216 gf11R1C0P217) gf11R1C0P218)) gf11R1C0P219) gf11R1C0P220) gf11R1C0P221) (.split 0 (.split 2 (.split 0 (.split 2 (.split 0 (.split 1 gf11R1C0P222 (.split 2 gf11R1C0P223 (.split 0 gf11R1C0P224 gf11R1C0P225))) gf11R1C0P226) gf11R1C0P227) gf11R1C0P228) gf11R1C0P229) gf11R1C0P230))
theorem gf11R1C0K16_ok : gf11R1C0K16.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := ⟨⟨⟨⟨⟨⟨⟨gf11R1C0P213_ok,gf11R1C0P214_ok⟩,gf11R1C0P215_ok⟩,⟨⟨gf11R1C0P216_ok,gf11R1C0P217_ok⟩,gf11R1C0P218_ok⟩⟩,gf11R1C0P219_ok⟩,gf11R1C0P220_ok⟩,gf11R1C0P221_ok⟩,⟨⟨⟨⟨⟨⟨gf11R1C0P222_ok,⟨gf11R1C0P223_ok,⟨gf11R1C0P224_ok,gf11R1C0P225_ok⟩⟩⟩,gf11R1C0P226_ok⟩,gf11R1C0P227_ok⟩,gf11R1C0P228_ok⟩,gf11R1C0P229_ok⟩,gf11R1C0P230_ok⟩⟩
#print axioms gf11R1C0K16_ok
end HTTrees.SpectralCert
