module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P195 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P195_ok :
    gf11R0C0P195.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P196 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P196_ok :
    gf11R0C0P196.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((129/40),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P197 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P197_ok :
    gf11R0C0P197.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((129/40),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P198 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P198_ok :
    gf11R0C0P198.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((129/40),(1043/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P199 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P199_ok :
    gf11R0C0P199.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((1043/320),(527/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P200 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P200_ok :
    gf11R0C0P200.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((129/40),(1043/320)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P201 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P201_ok :
    gf11R0C0P201.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((129/40),(1043/320)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P202 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P202_ok :
    gf11R0C0P202.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1043/320),(527/160)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P203 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P203_ok :
    gf11R0C0P203.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1043/320),(527/160)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P204 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P204_ok :
    gf11R0C0P204.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((129/40),(1043/320)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P205 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P205_ok :
    gf11R0C0P205.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((1043/320),(527/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P206 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P206_ok :
    gf11R0C0P206.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((129/40),(1043/320)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P207 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P207_ok :
    gf11R0C0P207.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((129/40),(1043/320)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P208 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P208_ok :
    gf11R0C0P208.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1043/320),(527/160)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P209 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P209_ok :
    gf11R0C0P209.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1043/320),(527/160)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P210 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P210_ok :
    gf11R0C0P210.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((129/40),(527/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P211 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P211_ok :
    gf11R0C0P211.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K16 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R0C0P195 (.split 2 (.split 0 gf11R0C0P196 gf11R0C0P197) (.split 0 (.split 1 gf11R0C0P198 gf11R0C0P199) (.split 1 (.split 2 gf11R0C0P200 gf11R0C0P201) (.split 2 gf11R0C0P202 gf11R0C0P203))))) (.split 0 (.split 2 (.split 0 (.split 1 gf11R0C0P204 gf11R0C0P205) (.split 1 (.split 2 gf11R0C0P206 gf11R0C0P207) (.split 2 gf11R0C0P208 gf11R0C0P209))) gf11R0C0P210) gf11R0C0P211))
theorem gf11R0C0K16_ok : gf11R0C0K16.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := ⟨⟨gf11R0C0P195_ok,⟨⟨gf11R0C0P196_ok,gf11R0C0P197_ok⟩,⟨⟨gf11R0C0P198_ok,gf11R0C0P199_ok⟩,⟨⟨gf11R0C0P200_ok,gf11R0C0P201_ok⟩,⟨gf11R0C0P202_ok,gf11R0C0P203_ok⟩⟩⟩⟩⟩,⟨⟨⟨⟨gf11R0C0P204_ok,gf11R0C0P205_ok⟩,⟨⟨gf11R0C0P206_ok,gf11R0C0P207_ok⟩,⟨gf11R0C0P208_ok,gf11R0C0P209_ok⟩⟩⟩,gf11R0C0P210_ok⟩,gf11R0C0P211_ok⟩⟩
#print axioms gf11R0C0K16_ok
end HTTrees.SpectralCert
