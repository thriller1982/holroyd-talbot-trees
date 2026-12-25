module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P124 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P124_ok :
    gf11R2C0P124.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(571/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P125 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P125_ok :
    gf11R2C0P125.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((571/160),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P126 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P126_ok :
    gf11R2C0P126.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((7/2),(571/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P127 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P127_ok :
    gf11R2C0P127.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((7/2),(571/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P128 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P128_ok :
    gf11R2C0P128.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((7/2),(571/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P129 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P129_ok :
    gf11R2C0P129.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((7/2),(1131/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P130 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P130_ok :
    gf11R2C0P130.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((1131/320),(571/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P131 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P131_ok :
    gf11R2C0P131.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((571/160),(291/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P132 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P132_ok :
    gf11R2C0P132.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((571/160),(291/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P133 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P133_ok :
    gf11R2C0P133.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((571/160),(291/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P134 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P134_ok :
    gf11R2C0P134.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((7/2),(571/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P135 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P135_ok :
    gf11R2C0P135.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((7/2),(571/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P136 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P136_ok :
    gf11R2C0P136.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((7/2),(571/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P137 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P137_ok :
    gf11R2C0P137.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((7/2),(571/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P138 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P138_ok :
    gf11R2C0P138.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((7/2),(571/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P139 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P139_ok :
    gf11R2C0P139.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((7/2),(571/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P140 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P140_ok :
    gf11R2C0P140.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((571/160),(291/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P141 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P141_ok :
    gf11R2C0P141.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((571/160),(291/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P142 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P142_ok :
    gf11R2C0P142.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((571/160),(291/80)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P143 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P143_ok :
    gf11R2C0P143.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((571/160),(291/80)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P144 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P144_ok :
    gf11R2C0P144.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((571/160),(291/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K10 : Cover (Fin 3) Bool := (.split 2 (.split 1 gf11R2C0P124 gf11R2C0P125) (.split 0 (.split 1 (.split 2 gf11R2C0P126 (.split 0 gf11R2C0P127 (.split 2 gf11R2C0P128 (.split 1 gf11R2C0P129 gf11R2C0P130)))) (.split 2 gf11R2C0P131 (.split 0 gf11R2C0P132 gf11R2C0P133))) (.split 1 (.split 2 (.split 0 gf11R2C0P134 (.split 2 gf11R2C0P135 gf11R2C0P136)) (.split 0 (.split 2 gf11R2C0P137 gf11R2C0P138) gf11R2C0P139)) (.split 2 (.split 0 gf11R2C0P140 gf11R2C0P141) (.split 0 (.split 2 gf11R2C0P142 gf11R2C0P143) gf11R2C0P144)))))
theorem gf11R2C0K10_ok : gf11R2C0K10.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R2C0P124_ok,gf11R2C0P125_ok⟩,⟨⟨⟨gf11R2C0P126_ok,⟨gf11R2C0P127_ok,⟨gf11R2C0P128_ok,⟨gf11R2C0P129_ok,gf11R2C0P130_ok⟩⟩⟩⟩,⟨gf11R2C0P131_ok,⟨gf11R2C0P132_ok,gf11R2C0P133_ok⟩⟩⟩,⟨⟨⟨gf11R2C0P134_ok,⟨gf11R2C0P135_ok,gf11R2C0P136_ok⟩⟩,⟨⟨gf11R2C0P137_ok,gf11R2C0P138_ok⟩,gf11R2C0P139_ok⟩⟩,⟨⟨gf11R2C0P140_ok,gf11R2C0P141_ok⟩,⟨⟨gf11R2C0P142_ok,gf11R2C0P143_ok⟩,gf11R2C0P144_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C0K10_ok
end HTTrees.SpectralCert
