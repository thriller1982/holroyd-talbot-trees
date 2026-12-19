module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P268 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P268_ok :
    gf11R1C0P268.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P269 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P269_ok :
    gf11R1C0P269.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((549/160),(7/2)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P270 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P270_ok :
    gf11R1C0P270.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((549/160),(1109/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P271 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P271_ok :
    gf11R1C0P271.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((549/160),(1109/320)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P272 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P272_ok :
    gf11R1C0P272.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((549/160),(1109/320)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P273 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P273_ok :
    gf11R1C0P273.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((1109/320),(7/2)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P274 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P274_ok :
    gf11R1C0P274.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1109/320),(7/2)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P275 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P275_ok :
    gf11R1C0P275.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1109/320),(7/2)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P276 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P276_ok :
    gf11R1C0P276.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((549/160),(1109/320)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P277 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P277_ok :
    gf11R1C0P277.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((549/160),(1109/320)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P278 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P278_ok :
    gf11R1C0P278.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((549/160),(1109/320)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P279 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P279_ok :
    gf11R1C0P279.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((1109/320),(7/2)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P280 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P280_ok :
    gf11R1C0P280.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1109/320),(7/2)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P281 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P281_ok :
    gf11R1C0P281.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1109/320),(7/2)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P282 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P282_ok :
    gf11R1C0P282.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((549/160),(7/2)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P283 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P283_ok :
    gf11R1C0P283.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K20 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R1C0P268 (.split 2 gf11R1C0P269 (.split 1 (.split 0 gf11R1C0P270 (.split 2 gf11R1C0P271 gf11R1C0P272)) (.split 0 gf11R1C0P273 (.split 2 gf11R1C0P274 gf11R1C0P275))))) (.split 0 (.split 2 (.split 1 (.split 0 gf11R1C0P276 (.split 2 gf11R1C0P277 gf11R1C0P278)) (.split 0 gf11R1C0P279 (.split 2 gf11R1C0P280 gf11R1C0P281))) gf11R1C0P282) gf11R1C0P283))
theorem gf11R1C0K20_ok : gf11R1C0K20.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := ⟨⟨gf11R1C0P268_ok,⟨gf11R1C0P269_ok,⟨⟨gf11R1C0P270_ok,⟨gf11R1C0P271_ok,gf11R1C0P272_ok⟩⟩,⟨gf11R1C0P273_ok,⟨gf11R1C0P274_ok,gf11R1C0P275_ok⟩⟩⟩⟩⟩,⟨⟨⟨⟨gf11R1C0P276_ok,⟨gf11R1C0P277_ok,gf11R1C0P278_ok⟩⟩,⟨gf11R1C0P279_ok,⟨gf11R1C0P280_ok,gf11R1C0P281_ok⟩⟩⟩,gf11R1C0P282_ok⟩,gf11R1C0P283_ok⟩⟩
#print axioms gf11R1C0K20_ok
end HTTrees.SpectralCert
