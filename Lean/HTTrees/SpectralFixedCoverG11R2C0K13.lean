module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P170 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P170_ok :
    gf11R2C0P170.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(593/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P171 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P171_ok :
    gf11R2C0P171.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((593/160),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P172 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P172_ok :
    gf11R2C0P172.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P173 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P173_ok :
    gf11R2C0P173.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((291/80),(593/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P174 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P174_ok :
    gf11R2C0P174.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((291/80),(593/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P175 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P175_ok :
    gf11R2C0P175.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((291/80),(593/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P176 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P176_ok :
    gf11R2C0P176.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((291/80),(593/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P177 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P177_ok :
    gf11R2C0P177.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P178 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P178_ok :
    gf11R2C0P178.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((593/160),(151/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P179 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P179_ok :
    gf11R2C0P179.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((593/160),(151/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P180 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P180_ok :
    gf11R2C0P180.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((593/160),(151/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K13 : Cover (Fin 3) Bool := (.split 2 (.split 1 gf11R2C0P170 gf11R2C0P171) (.split 1 (.split 0 gf11R2C0P172 (.split 2 gf11R2C0P173 (.split 0 (.split 2 gf11R2C0P174 gf11R2C0P175) gf11R2C0P176))) (.split 0 gf11R2C0P177 (.split 2 gf11R2C0P178 (.split 0 gf11R2C0P179 gf11R2C0P180)))))
theorem gf11R2C0K13_ok : gf11R2C0K13.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := ⟨⟨gf11R2C0P170_ok,gf11R2C0P171_ok⟩,⟨⟨gf11R2C0P172_ok,⟨gf11R2C0P173_ok,⟨⟨gf11R2C0P174_ok,gf11R2C0P175_ok⟩,gf11R2C0P176_ok⟩⟩⟩,⟨gf11R2C0P177_ok,⟨gf11R2C0P178_ok,⟨gf11R2C0P179_ok,gf11R2C0P180_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C0K13_ok
end HTTrees.SpectralCert
