module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P348 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P348_ok :
    gf11R1C0P348.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((269/80),(1087/320)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P349 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P349_ok :
    gf11R1C0P349.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((269/80),(1087/320)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P350 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P350_ok :
    gf11R1C0P350.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((269/80),(1087/320)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P351 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P351_ok :
    gf11R1C0P351.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1087/320),(549/160)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P352 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P352_ok :
    gf11R1C0P352.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(2461779/6400000)),((1087/320),(549/160)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P353 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P353_ok :
    gf11R1C0P353.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2461779/6400000),(1231531/3200000)),((1087/320),(549/160)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P354 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P354_ok :
    gf11R1C0P354.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((269/80),(549/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P355 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P355_ok :
    gf11R1C0P355.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P356 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P356_ok :
    gf11R1C0P356.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P357 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P357_ok :
    gf11R1C0P357.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((549/160),(1109/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P358 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P358_ok :
    gf11R1C0P358.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((549/160),(1109/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P359 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P359_ok :
    gf11R1C0P359.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1109/320),(7/2)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P360 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P360_ok :
    gf11R1C0P360.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((1109/320),(7/2)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P361 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P361_ok :
    gf11R1C0P361.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P362 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P362_ok :
    gf11R1C0P362.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P363 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P363_ok :
    gf11R1C0P363.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P364 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P364_ok :
    gf11R1C0P364.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K24 : Cover (Fin 3) Bool := (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R1C0P348 (.split 0 gf11R1C0P349 gf11R1C0P350)) (.split 2 gf11R1C0P351 (.split 0 gf11R1C0P352 gf11R1C0P353))) gf11R1C0P354) gf11R1C0P355) gf11R1C0P356) (.split 0 (.split 2 (.split 1 (.split 0 gf11R1C0P357 gf11R1C0P358) (.split 0 gf11R1C0P359 gf11R1C0P360)) gf11R1C0P361) gf11R1C0P362)) gf11R1C0P363) gf11R1C0P364)
theorem gf11R1C0K24_ok : gf11R1C0K24.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 2) := ⟨⟨⟨⟨⟨⟨⟨⟨gf11R1C0P348_ok,⟨gf11R1C0P349_ok,gf11R1C0P350_ok⟩⟩,⟨gf11R1C0P351_ok,⟨gf11R1C0P352_ok,gf11R1C0P353_ok⟩⟩⟩,gf11R1C0P354_ok⟩,gf11R1C0P355_ok⟩,gf11R1C0P356_ok⟩,⟨⟨⟨⟨gf11R1C0P357_ok,gf11R1C0P358_ok⟩,⟨gf11R1C0P359_ok,gf11R1C0P360_ok⟩⟩,gf11R1C0P361_ok⟩,gf11R1C0P362_ok⟩⟩,gf11R1C0P363_ok⟩,gf11R1C0P364_ok⟩
#print axioms gf11R1C0K24_ok
end HTTrees.SpectralCert
