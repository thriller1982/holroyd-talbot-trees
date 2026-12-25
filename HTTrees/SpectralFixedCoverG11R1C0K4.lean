module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P39_ok :
    gf11R1C0P39.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(101/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P40_ok :
    gf11R1C0P40.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P41_ok :
    gf11R1C0P41.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((247/80),(999/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P42_ok :
    gf11R1C0P42.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((999/320),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P43_ok :
    gf11R1C0P43.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((999/320),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P44 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P44_ok :
    gf11R1C0P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((999/320),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P45_ok :
    gf11R1C0P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((101/32),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P46_ok :
    gf11R1C0P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P47_ok :
    gf11R1C0P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P48_ok :
    gf11R1C0P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P49_ok :
    gf11R1C0P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P50_ok :
    gf11R1C0P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((101/32),(1021/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P51_ok :
    gf11R1C0P51.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((1021/320),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P52_ok :
    gf11R1C0P52.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((101/32),(1021/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P53 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P53_ok :
    gf11R1C0P53.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((101/32),(1021/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P54_ok :
    gf11R1C0P54.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((1021/320),(129/40)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P55 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P55_ok :
    gf11R1C0P55.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((1021/320),(129/40)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P56 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P56_ok :
    gf11R1C0P56.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((1021/320),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K4 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R1C0P39 (.split 0 gf11R1C0P40 (.split 1 gf11R1C0P41 (.split 2 gf11R1C0P42 (.split 0 gf11R1C0P43 gf11R1C0P44))))) (.split 2 gf11R1C0P45 (.split 0 (.split 2 gf11R1C0P46 (.split 0 gf11R1C0P47 gf11R1C0P48)) (.split 2 (.split 0 gf11R1C0P49 (.split 1 gf11R1C0P50 gf11R1C0P51)) (.split 1 (.split 0 gf11R1C0P52 gf11R1C0P53) (.split 0 (.split 2 gf11R1C0P54 gf11R1C0P55) gf11R1C0P56))))))
theorem gf11R1C0K4_ok : gf11R1C0K4.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) := ⟨⟨gf11R1C0P39_ok,⟨gf11R1C0P40_ok,⟨gf11R1C0P41_ok,⟨gf11R1C0P42_ok,⟨gf11R1C0P43_ok,gf11R1C0P44_ok⟩⟩⟩⟩⟩,⟨gf11R1C0P45_ok,⟨⟨gf11R1C0P46_ok,⟨gf11R1C0P47_ok,gf11R1C0P48_ok⟩⟩,⟨⟨gf11R1C0P49_ok,⟨gf11R1C0P50_ok,gf11R1C0P51_ok⟩⟩,⟨⟨gf11R1C0P52_ok,gf11R1C0P53_ok⟩,⟨⟨gf11R1C0P54_ok,gf11R1C0P55_ok⟩,gf11R1C0P56_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R1C0K4_ok
end HTTrees.SpectralCert
