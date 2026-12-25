module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P250 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P250_ok :
    gf11R1C0P250.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P251 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P251_ok :
    gf11R1C0P251.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P252 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P252_ok :
    gf11R1C0P252.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((269/80),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P253 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P253_ok :
    gf11R1C0P253.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((269/80),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P254 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P254_ok :
    gf11R1C0P254.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((269/80),(1087/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P255 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P255_ok :
    gf11R1C0P255.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((1087/320),(549/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P256 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P256_ok :
    gf11R1C0P256.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((269/80),(1087/320)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P257 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P257_ok :
    gf11R1C0P257.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((269/80),(1087/320)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P258 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P258_ok :
    gf11R1C0P258.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1087/320),(549/160)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P259 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P259_ok :
    gf11R1C0P259.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1087/320),(549/160)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P260 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P260_ok :
    gf11R1C0P260.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((269/80),(1087/320)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P261 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P261_ok :
    gf11R1C0P261.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((1087/320),(549/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P262 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P262_ok :
    gf11R1C0P262.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((269/80),(1087/320)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P263 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P263_ok :
    gf11R1C0P263.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((269/80),(1087/320)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P264 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P264_ok :
    gf11R1C0P264.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1087/320),(549/160)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P265 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P265_ok :
    gf11R1C0P265.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1087/320),(549/160)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P266 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P266_ok :
    gf11R1C0P266.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P267 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P267_ok :
    gf11R1C0P267.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K19 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 2 gf11R1C0P250 gf11R1C0P251) (.split 2 (.split 0 gf11R1C0P252 gf11R1C0P253) (.split 0 (.split 1 gf11R1C0P254 gf11R1C0P255) (.split 1 (.split 2 gf11R1C0P256 gf11R1C0P257) (.split 2 gf11R1C0P258 gf11R1C0P259))))) (.split 0 (.split 2 (.split 0 (.split 1 gf11R1C0P260 gf11R1C0P261) (.split 1 (.split 2 gf11R1C0P262 gf11R1C0P263) (.split 2 gf11R1C0P264 gf11R1C0P265))) gf11R1C0P266) gf11R1C0P267))
theorem gf11R1C0K19_ok : gf11R1C0K19.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := ⟨⟨⟨gf11R1C0P250_ok,gf11R1C0P251_ok⟩,⟨⟨gf11R1C0P252_ok,gf11R1C0P253_ok⟩,⟨⟨gf11R1C0P254_ok,gf11R1C0P255_ok⟩,⟨⟨gf11R1C0P256_ok,gf11R1C0P257_ok⟩,⟨gf11R1C0P258_ok,gf11R1C0P259_ok⟩⟩⟩⟩⟩,⟨⟨⟨⟨gf11R1C0P260_ok,gf11R1C0P261_ok⟩,⟨⟨gf11R1C0P262_ok,gf11R1C0P263_ok⟩,⟨gf11R1C0P264_ok,gf11R1C0P265_ok⟩⟩⟩,gf11R1C0P266_ok⟩,gf11R1C0P267_ok⟩⟩
#print axioms gf11R1C0K19_ok
end HTTrees.SpectralCert
