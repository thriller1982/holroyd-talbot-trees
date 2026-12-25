module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P66_ok :
    gf11R2C0P66.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P67_ok :
    gf11R2C0P67.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P68_ok :
    gf11R2C0P68.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((549/160),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P69_ok :
    gf11R2C0P69.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P70_ok :
    gf11R2C0P70.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P71 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P71_ok :
    gf11R2C0P71.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P72_ok :
    gf11R2C0P72.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P73_ok :
    gf11R2C0P73.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P74_ok :
    gf11R2C0P74.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P75_ok :
    gf11R2C0P75.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P76_ok :
    gf11R2C0P76.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P77_ok :
    gf11R2C0P77.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P78 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P78_ok :
    gf11R2C0P78.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((269/80),(549/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P79 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P79_ok :
    gf11R2C0P79.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P80_ok :
    gf11R2C0P80.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P81_ok :
    gf11R2C0P81.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P82_ok :
    gf11R2C0P82.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((549/160),(7/2)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P83 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P83_ok :
    gf11R2C0P83.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((549/160),(7/2)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P84 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P84_ok :
    gf11R2C0P84.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K6 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R2C0P66 (.split 1 gf11R2C0P67 gf11R2C0P68)) (.split 0 (.split 1 (.split 2 gf11R2C0P69 (.split 0 gf11R2C0P70 gf11R2C0P71)) (.split 2 gf11R2C0P72 (.split 0 gf11R2C0P73 gf11R2C0P74))) (.split 1 (.split 2 (.split 0 gf11R2C0P75 gf11R2C0P76) (.split 0 (.split 2 gf11R2C0P77 gf11R2C0P78) gf11R2C0P79)) (.split 2 (.split 0 gf11R2C0P80 gf11R2C0P81) (.split 0 (.split 2 gf11R2C0P82 gf11R2C0P83) gf11R2C0P84)))))
theorem gf11R2C0K6_ok : gf11R2C0K6.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0) := ⟨⟨gf11R2C0P66_ok,⟨gf11R2C0P67_ok,gf11R2C0P68_ok⟩⟩,⟨⟨⟨gf11R2C0P69_ok,⟨gf11R2C0P70_ok,gf11R2C0P71_ok⟩⟩,⟨gf11R2C0P72_ok,⟨gf11R2C0P73_ok,gf11R2C0P74_ok⟩⟩⟩,⟨⟨⟨gf11R2C0P75_ok,gf11R2C0P76_ok⟩,⟨⟨gf11R2C0P77_ok,gf11R2C0P78_ok⟩,gf11R2C0P79_ok⟩⟩,⟨⟨gf11R2C0P80_ok,gf11R2C0P81_ok⟩,⟨⟨gf11R2C0P82_ok,gf11R2C0P83_ok⟩,gf11R2C0P84_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C0K6_ok
end HTTrees.SpectralCert
