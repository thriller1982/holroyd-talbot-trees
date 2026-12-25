module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P102 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P102_ok :
    gf11R0C0P102.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(101/32)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P103 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P103_ok :
    gf11R0C0P103.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((247/80),(101/32)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P104 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P104_ok :
    gf11R0C0P104.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((247/80),(999/320)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P105 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P105_ok :
    gf11R0C0P105.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((999/320),(101/32)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P106 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P106_ok :
    gf11R0C0P106.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((999/320),(101/32)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P107 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P107_ok :
    gf11R0C0P107.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((999/320),(101/32)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P108 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P108_ok :
    gf11R0C0P108.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((247/80),(101/32)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P109 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P109_ok :
    gf11R0C0P109.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((247/80),(999/320)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P110 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P110_ok :
    gf11R0C0P110.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((999/320),(101/32)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P111 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P111_ok :
    gf11R0C0P111.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((999/320),(101/32)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P112 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P112_ok :
    gf11R0C0P112.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((999/320),(101/32)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P113 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P113_ok :
    gf11R0C0P113.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((247/80),(999/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P114 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P114_ok :
    gf11R0C0P114.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((247/80),(999/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P115 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P115_ok :
    gf11R0C0P115.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((247/80),(999/320)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P116_ok :
    gf11R0C0P116.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((999/320),(101/32)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P117 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P117_ok :
    gf11R0C0P117.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((999/320),(101/32)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P118 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P118_ok :
    gf11R0C0P118.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((999/320),(101/32)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P119 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P119_ok :
    gf11R0C0P119.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((999/320),(101/32)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K8 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P102 (.split 0 gf11R0C0P103 (.split 1 gf11R0C0P104 (.split 2 gf11R0C0P105 (.split 0 gf11R0C0P106 gf11R0C0P107))))) (.split 2 (.split 0 gf11R0C0P108 (.split 1 gf11R0C0P109 (.split 2 gf11R0C0P110 (.split 0 gf11R0C0P111 gf11R0C0P112)))) (.split 1 (.split 0 (.split 2 gf11R0C0P113 gf11R0C0P114) gf11R0C0P115) (.split 0 (.split 2 (.split 0 gf11R0C0P116 gf11R0C0P117) gf11R0C0P118) gf11R0C0P119))))
theorem gf11R0C0K8_ok : gf11R0C0K8.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) := ⟨⟨gf11R0C0P102_ok,⟨gf11R0C0P103_ok,⟨gf11R0C0P104_ok,⟨gf11R0C0P105_ok,⟨gf11R0C0P106_ok,gf11R0C0P107_ok⟩⟩⟩⟩⟩,⟨⟨gf11R0C0P108_ok,⟨gf11R0C0P109_ok,⟨gf11R0C0P110_ok,⟨gf11R0C0P111_ok,gf11R0C0P112_ok⟩⟩⟩⟩,⟨⟨⟨gf11R0C0P113_ok,gf11R0C0P114_ok⟩,gf11R0C0P115_ok⟩,⟨⟨⟨gf11R0C0P116_ok,gf11R0C0P117_ok⟩,gf11R0C0P118_ok⟩,gf11R0C0P119_ok⟩⟩⟩⟩
#print axioms gf11R0C0K8_ok
end HTTrees.SpectralCert
