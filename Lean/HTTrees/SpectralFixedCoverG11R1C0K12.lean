module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P135 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P135_ok :
    gf11R1C0P135.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P136 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P136_ok :
    gf11R1C0P136.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((527/160),(269/80)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P137 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P137_ok :
    gf11R1C0P137.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((527/160),(269/80)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P138 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P138_ok :
    gf11R1C0P138.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((527/160),(213/64)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P139 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P139_ok :
    gf11R1C0P139.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((213/64),(269/80)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P140 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P140_ok :
    gf11R1C0P140.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((527/160),(213/64)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P141 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P141_ok :
    gf11R1C0P141.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((527/160),(213/64)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P142 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P142_ok :
    gf11R1C0P142.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((213/64),(269/80)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P143 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P143_ok :
    gf11R1C0P143.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((213/64),(269/80)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P144 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P144_ok :
    gf11R1C0P144.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((527/160),(213/64)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P145 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P145_ok :
    gf11R1C0P145.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((527/160),(213/64)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P146 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P146_ok :
    gf11R1C0P146.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((527/160),(213/64)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P147 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P147_ok :
    gf11R1C0P147.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((213/64),(269/80)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P148 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P148_ok :
    gf11R1C0P148.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((213/64),(269/80)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P149 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P149_ok :
    gf11R1C0P149.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((213/64),(269/80)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P150 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P150_ok :
    gf11R1C0P150.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((527/160),(269/80)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P151 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P151_ok :
    gf11R1C0P151.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K12 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R1C0P135 (.split 2 (.split 0 gf11R1C0P136 gf11R1C0P137) (.split 0 (.split 1 gf11R1C0P138 gf11R1C0P139) (.split 1 (.split 2 gf11R1C0P140 gf11R1C0P141) (.split 2 gf11R1C0P142 gf11R1C0P143))))) (.split 0 (.split 2 (.split 1 (.split 0 gf11R1C0P144 (.split 2 gf11R1C0P145 gf11R1C0P146)) (.split 0 gf11R1C0P147 (.split 2 gf11R1C0P148 gf11R1C0P149))) gf11R1C0P150) gf11R1C0P151))
theorem gf11R1C0K12_ok : gf11R1C0K12.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := ⟨⟨gf11R1C0P135_ok,⟨⟨gf11R1C0P136_ok,gf11R1C0P137_ok⟩,⟨⟨gf11R1C0P138_ok,gf11R1C0P139_ok⟩,⟨⟨gf11R1C0P140_ok,gf11R1C0P141_ok⟩,⟨gf11R1C0P142_ok,gf11R1C0P143_ok⟩⟩⟩⟩⟩,⟨⟨⟨⟨gf11R1C0P144_ok,⟨gf11R1C0P145_ok,gf11R1C0P146_ok⟩⟩,⟨gf11R1C0P147_ok,⟨gf11R1C0P148_ok,gf11R1C0P149_ok⟩⟩⟩,gf11R1C0P150_ok⟩,gf11R1C0P151_ok⟩⟩
#print axioms gf11R1C0K12_ok
end HTTrees.SpectralCert
