module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P451 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P451_ok :
    gf11R0C0P451.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P452 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P452_ok :
    gf11R0C0P452.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P453 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P453_ok :
    gf11R0C0P453.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P454 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P454_ok :
    gf11R0C0P454.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((291/80),(593/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P455 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P455_ok :
    gf11R0C0P455.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((291/80),(593/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P456 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P456_ok :
    gf11R0C0P456.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P457 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P457_ok :
    gf11R0C0P457.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((291/80),(593/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P458 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P458_ok :
    gf11R0C0P458.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((291/80),(593/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P459 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P459_ok :
    gf11R0C0P459.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P460 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P460_ok :
    gf11R0C0P460.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((593/160),(151/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P461 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P461_ok :
    gf11R0C0P461.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((593/160),(151/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P462 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P462_ok :
    gf11R0C0P462.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K35 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P451 (.split 1 gf11R0C0P452 gf11R0C0P453)) (.split 2 (.split 1 (.split 0 gf11R0C0P454 gf11R0C0P455) gf11R0C0P456) (.split 1 (.split 0 (.split 2 gf11R0C0P457 gf11R0C0P458) gf11R0C0P459) (.split 0 (.split 2 gf11R0C0P460 gf11R0C0P461) gf11R0C0P462))))
theorem gf11R0C0K35_ok : gf11R0C0K35.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := ⟨⟨gf11R0C0P451_ok,⟨gf11R0C0P452_ok,gf11R0C0P453_ok⟩⟩,⟨⟨⟨gf11R0C0P454_ok,gf11R0C0P455_ok⟩,gf11R0C0P456_ok⟩,⟨⟨⟨gf11R0C0P457_ok,gf11R0C0P458_ok⟩,gf11R0C0P459_ok⟩,⟨⟨gf11R0C0P460_ok,gf11R0C0P461_ok⟩,gf11R0C0P462_ok⟩⟩⟩⟩
#print axioms gf11R0C0K35_ok
end HTTrees.SpectralCert
