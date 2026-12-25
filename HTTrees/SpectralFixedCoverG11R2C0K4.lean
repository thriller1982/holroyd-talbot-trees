module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P41_ok :
    gf11R2C0P41.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(527/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P42_ok :
    gf11R2C0P42.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P43_ok :
    gf11R2C0P43.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P44_ok :
    gf11R2C0P44.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((527/160),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P45_ok :
    gf11R2C0P45.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P46_ok :
    gf11R2C0P46.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P47_ok :
    gf11R2C0P47.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((527/160),(213/64)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P48_ok :
    gf11R2C0P48.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((213/64),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P49 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P49_ok :
    gf11R2C0P49.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((213/64),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K4 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R2C0P41 (.split 0 gf11R2C0P42 gf11R2C0P43)) (.split 2 gf11R2C0P44 (.split 0 gf11R2C0P45 (.split 2 gf11R2C0P46 (.split 1 gf11R2C0P47 (.split 0 gf11R2C0P48 gf11R2C0P49))))))
theorem gf11R2C0K4_ok : gf11R2C0K4.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R2C0P41_ok,⟨gf11R2C0P42_ok,gf11R2C0P43_ok⟩⟩,⟨gf11R2C0P44_ok,⟨gf11R2C0P45_ok,⟨gf11R2C0P46_ok,⟨gf11R2C0P47_ok,⟨gf11R2C0P48_ok,gf11R2C0P49_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R2C0K4_ok
end HTTrees.SpectralCert
