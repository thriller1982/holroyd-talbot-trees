module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P38_ok :
    gf11R0C0P38.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(483/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P39_ok :
    gf11R0C0P39.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((59/20),(483/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P40_ok :
    gf11R0C0P40.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((59/20),(483/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P41_ok :
    gf11R0C0P41.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((483/160),(247/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P42_ok :
    gf11R0C0P42.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((483/160),(247/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P43_ok :
    gf11R0C0P43.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((483/160),(247/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P44_ok :
    gf11R0C0P44.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((483/160),(977/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P45_ok :
    gf11R0C0P45.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((977/320),(247/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P46 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P46_ok :
    gf11R0C0P46.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((977/320),(247/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K3 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R0C0P38 (.split 0 gf11R0C0P39 gf11R0C0P40)) (.split 2 gf11R0C0P41 (.split 0 gf11R0C0P42 (.split 2 gf11R0C0P43 (.split 1 gf11R0C0P44 (.split 0 gf11R0C0P45 gf11R0C0P46))))))
theorem gf11R0C0K3_ok : gf11R0C0K3.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R0C0P38_ok,⟨gf11R0C0P39_ok,gf11R0C0P40_ok⟩⟩,⟨gf11R0C0P41_ok,⟨gf11R0C0P42_ok,⟨gf11R0C0P43_ok,⟨gf11R0C0P44_ok,⟨gf11R0C0P45_ok,gf11R0C0P46_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R0C0K3_ok
end HTTrees.SpectralCert
