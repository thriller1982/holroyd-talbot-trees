module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P85_ok :
    gf11R2C0P85.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P86_ok :
    gf11R2C0P86.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P87_ok :
    gf11R2C0P87.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P88_ok :
    gf11R2C0P88.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P89 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P89_ok :
    gf11R2C0P89.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P90 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P90_ok :
    gf11R2C0P90.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(549/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P91 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P91_ok :
    gf11R2C0P91.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((269/80),(549/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P92 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P92_ok :
    gf11R2C0P92.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((269/80),(549/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P93 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P93_ok :
    gf11R2C0P93.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((269/80),(549/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P94 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P94_ok :
    gf11R2C0P94.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P95 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P95_ok :
    gf11R2C0P95.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(7/2)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P96 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P96_ok :
    gf11R2C0P96.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P97 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P97_ok :
    gf11R2C0P97.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P98 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P98_ok :
    gf11R2C0P98.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P99 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P99_ok :
    gf11R2C0P99.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P100 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P100_ok :
    gf11R2C0P100.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P101 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P101_ok :
    gf11R2C0P101.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P102 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P102_ok :
    gf11R2C0P102.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P103 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P103_ok :
    gf11R2C0P103.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P104 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P104_ok :
    gf11R2C0P104.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P105 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P105_ok :
    gf11R2C0P105.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P106 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P106_ok :
    gf11R2C0P106.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P107 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P107_ok :
    gf11R2C0P107.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P108 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P108_ok :
    gf11R2C0P108.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K7 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 1 (.split 2 gf11R2C0P85 gf11R2C0P86) (.split 2 gf11R2C0P87 (.split 0 gf11R2C0P88 gf11R2C0P89))) (.split 1 (.split 2 gf11R2C0P90 (.split 0 (.split 2 gf11R2C0P91 gf11R2C0P92) gf11R2C0P93)) (.split 2 (.split 0 gf11R2C0P94 gf11R2C0P95) (.split 0 (.split 2 gf11R2C0P96 gf11R2C0P97) gf11R2C0P98)))) (.split 1 (.split 0 (.split 2 (.split 0 (.split 2 gf11R2C0P99 gf11R2C0P100) gf11R2C0P101) gf11R2C0P102) gf11R2C0P103) (.split 0 (.split 2 (.split 0 (.split 2 gf11R2C0P104 gf11R2C0P105) gf11R2C0P106) gf11R2C0P107) gf11R2C0P108)))
theorem gf11R2C0K7_ok : gf11R2C0K7.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0) := ⟨⟨⟨⟨gf11R2C0P85_ok,gf11R2C0P86_ok⟩,⟨gf11R2C0P87_ok,⟨gf11R2C0P88_ok,gf11R2C0P89_ok⟩⟩⟩,⟨⟨gf11R2C0P90_ok,⟨⟨gf11R2C0P91_ok,gf11R2C0P92_ok⟩,gf11R2C0P93_ok⟩⟩,⟨⟨gf11R2C0P94_ok,gf11R2C0P95_ok⟩,⟨⟨gf11R2C0P96_ok,gf11R2C0P97_ok⟩,gf11R2C0P98_ok⟩⟩⟩⟩,⟨⟨⟨⟨⟨gf11R2C0P99_ok,gf11R2C0P100_ok⟩,gf11R2C0P101_ok⟩,gf11R2C0P102_ok⟩,gf11R2C0P103_ok⟩,⟨⟨⟨⟨gf11R2C0P104_ok,gf11R2C0P105_ok⟩,gf11R2C0P106_ok⟩,gf11R2C0P107_ok⟩,gf11R2C0P108_ok⟩⟩⟩
#print axioms gf11R2C0K7_ok
end HTTrees.SpectralCert
