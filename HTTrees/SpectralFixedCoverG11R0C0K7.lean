module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P82_ok :
    gf11R0C0P82.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P83_ok :
    gf11R0C0P83.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P84_ok :
    gf11R0C0P84.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((101/32),(129/40)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P85_ok :
    gf11R0C0P85.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((101/32),(1021/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P86_ok :
    gf11R0C0P86.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((1021/320),(129/40)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P87_ok :
    gf11R0C0P87.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((1021/320),(129/40)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P88_ok :
    gf11R0C0P88.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P89 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P89_ok :
    gf11R0C0P89.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((101/32),(129/40)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P90 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P90_ok :
    gf11R0C0P90.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((101/32),(1021/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P91 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P91_ok :
    gf11R0C0P91.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((101/32),(1021/320)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P92 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P92_ok :
    gf11R0C0P92.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((101/32),(1021/320)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P93 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P93_ok :
    gf11R0C0P93.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((1021/320),(129/40)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P94 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P94_ok :
    gf11R0C0P94.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1021/320),(129/40)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P95 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P95_ok :
    gf11R0C0P95.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1021/320),(129/40)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P96 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P96_ok :
    gf11R0C0P96.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((101/32),(1021/320)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P97 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P97_ok :
    gf11R0C0P97.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((1021/320),(129/40)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P98 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P98_ok :
    gf11R0C0P98.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1021/320),(129/40)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P99 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P99_ok :
    gf11R0C0P99.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1021/320),(129/40)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P100 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P100_ok :
    gf11R0C0P100.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((101/32),(129/40)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P101 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P101_ok :
    gf11R0C0P101.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K7 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P82 (.split 0 gf11R0C0P83 (.split 2 gf11R0C0P84 (.split 1 gf11R0C0P85 (.split 0 gf11R0C0P86 gf11R0C0P87))))) (.split 2 (.split 0 gf11R0C0P88 (.split 2 gf11R0C0P89 (.split 1 (.split 0 gf11R0C0P90 (.split 2 gf11R0C0P91 gf11R0C0P92)) (.split 0 gf11R0C0P93 (.split 2 gf11R0C0P94 gf11R0C0P95))))) (.split 0 (.split 2 (.split 1 gf11R0C0P96 (.split 0 gf11R0C0P97 (.split 2 gf11R0C0P98 gf11R0C0P99))) gf11R0C0P100) gf11R0C0P101)))
theorem gf11R0C0K7_ok : gf11R0C0K7.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := ⟨⟨gf11R0C0P82_ok,⟨gf11R0C0P83_ok,⟨gf11R0C0P84_ok,⟨gf11R0C0P85_ok,⟨gf11R0C0P86_ok,gf11R0C0P87_ok⟩⟩⟩⟩⟩,⟨⟨gf11R0C0P88_ok,⟨gf11R0C0P89_ok,⟨⟨gf11R0C0P90_ok,⟨gf11R0C0P91_ok,gf11R0C0P92_ok⟩⟩,⟨gf11R0C0P93_ok,⟨gf11R0C0P94_ok,gf11R0C0P95_ok⟩⟩⟩⟩⟩,⟨⟨⟨gf11R0C0P96_ok,⟨gf11R0C0P97_ok,⟨gf11R0C0P98_ok,gf11R0C0P99_ok⟩⟩⟩,gf11R0C0P100_ok⟩,gf11R0C0P101_ok⟩⟩⟩
#print axioms gf11R0C0K7_ok
end HTTrees.SpectralCert
