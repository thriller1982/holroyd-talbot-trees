module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P396 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P396_ok :
    gf11R1C0P396.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((7/2),(571/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P397 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P397_ok :
    gf11R1C0P397.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((7/2),(571/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P398 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P398_ok :
    gf11R1C0P398.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((7/2),(571/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P399 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P399_ok :
    gf11R1C0P399.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((7/2),(1131/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P400 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P400_ok :
    gf11R1C0P400.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((7/2),(1131/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P401 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P401_ok :
    gf11R1C0P401.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((1131/320),(571/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P402 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P402_ok :
    gf11R1C0P402.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P403 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P403_ok :
    gf11R1C0P403.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P404 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P404_ok :
    gf11R1C0P404.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P405 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P405_ok :
    gf11R1C0P405.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((7/2),(571/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P406 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P406_ok :
    gf11R1C0P406.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((7/2),(571/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P407 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P407_ok :
    gf11R1C0P407.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((7/2),(1131/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P408 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P408_ok :
    gf11R1C0P408.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((7/2),(1131/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P409 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P409_ok :
    gf11R1C0P409.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((1131/320),(571/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P410 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P410_ok :
    gf11R1C0P410.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((7/2),(1131/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P411 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P411_ok :
    gf11R1C0P411.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((7/2),(1131/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P412 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P412_ok :
    gf11R1C0P412.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1131/320),(571/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P413 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P413_ok :
    gf11R1C0P413.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((7/2),(571/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P414 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P414_ok :
    gf11R1C0P414.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((7/2),(571/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P415 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P415_ok :
    gf11R1C0P415.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P416 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P416_ok :
    gf11R1C0P416.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P417 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P417_ok :
    gf11R1C0P417.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P418 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P418_ok :
    gf11R1C0P418.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P419 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P419_ok :
    gf11R1C0P419.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K28 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 2 gf11R1C0P396 (.split 0 gf11R1C0P397 (.split 2 gf11R1C0P398 (.split 1 (.split 0 gf11R1C0P399 gf11R1C0P400) gf11R1C0P401)))) (.split 2 gf11R1C0P402 (.split 0 gf11R1C0P403 gf11R1C0P404))) (.split 1 (.split 2 (.split 0 gf11R1C0P405 (.split 2 gf11R1C0P406 (.split 1 (.split 0 gf11R1C0P407 gf11R1C0P408) gf11R1C0P409))) (.split 0 (.split 2 (.split 1 (.split 0 gf11R1C0P410 gf11R1C0P411) gf11R1C0P412) gf11R1C0P413) gf11R1C0P414)) (.split 2 (.split 0 gf11R1C0P415 gf11R1C0P416) (.split 0 (.split 2 gf11R1C0P417 gf11R1C0P418) gf11R1C0P419))))
theorem gf11R1C0K28_ok : gf11R1C0K28.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := ⟨⟨⟨gf11R1C0P396_ok,⟨gf11R1C0P397_ok,⟨gf11R1C0P398_ok,⟨⟨gf11R1C0P399_ok,gf11R1C0P400_ok⟩,gf11R1C0P401_ok⟩⟩⟩⟩,⟨gf11R1C0P402_ok,⟨gf11R1C0P403_ok,gf11R1C0P404_ok⟩⟩⟩,⟨⟨⟨gf11R1C0P405_ok,⟨gf11R1C0P406_ok,⟨⟨gf11R1C0P407_ok,gf11R1C0P408_ok⟩,gf11R1C0P409_ok⟩⟩⟩,⟨⟨⟨⟨gf11R1C0P410_ok,gf11R1C0P411_ok⟩,gf11R1C0P412_ok⟩,gf11R1C0P413_ok⟩,gf11R1C0P414_ok⟩⟩,⟨⟨gf11R1C0P415_ok,gf11R1C0P416_ok⟩,⟨⟨gf11R1C0P417_ok,gf11R1C0P418_ok⟩,gf11R1C0P419_ok⟩⟩⟩⟩
#print axioms gf11R1C0K28_ok
end HTTrees.SpectralCert
