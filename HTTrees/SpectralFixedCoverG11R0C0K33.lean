module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P421 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P421_ok :
    gf11R0C0P421.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(571/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P422 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P422_ok :
    gf11R0C0P422.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((571/160),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P423 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P423_ok :
    gf11R0C0P423.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((7/2),(571/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P424 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P424_ok :
    gf11R0C0P424.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((7/2),(571/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P425 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P425_ok :
    gf11R0C0P425.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((7/2),(571/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P426 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P426_ok :
    gf11R0C0P426.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((7/2),(571/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P427 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P427_ok :
    gf11R0C0P427.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((7/2),(571/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P428 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P428_ok :
    gf11R0C0P428.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((571/160),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P429 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P429_ok :
    gf11R0C0P429.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((571/160),(291/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P430 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P430_ok :
    gf11R0C0P430.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((571/160),(291/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P431 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P431_ok :
    gf11R0C0P431.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((571/160),(291/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K33 : Cover (Fin 3) Bool := (.split 2 (.split 1 gf11R0C0P421 gf11R0C0P422) (.split 1 (.split 0 gf11R0C0P423 (.split 2 gf11R0C0P424 (.split 0 (.split 2 gf11R0C0P425 gf11R0C0P426) gf11R0C0P427))) (.split 0 gf11R0C0P428 (.split 2 gf11R0C0P429 (.split 0 gf11R0C0P430 gf11R0C0P431)))))
theorem gf11R0C0K33_ok : gf11R0C0K33.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R0C0P421_ok,gf11R0C0P422_ok⟩,⟨⟨gf11R0C0P423_ok,⟨gf11R0C0P424_ok,⟨⟨gf11R0C0P425_ok,gf11R0C0P426_ok⟩,gf11R0C0P427_ok⟩⟩⟩,⟨gf11R0C0P428_ok,⟨gf11R0C0P429_ok,⟨gf11R0C0P430_ok,gf11R0C0P431_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C0K33_ok
end HTTrees.SpectralCert
