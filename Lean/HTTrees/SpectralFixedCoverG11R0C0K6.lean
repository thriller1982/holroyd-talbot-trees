module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P70_ok :
    gf11R0C0P70.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((247/80),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P71 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P71_ok :
    gf11R0C0P71.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((247/80),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P72_ok :
    gf11R0C0P72.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((247/80),(999/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P73_ok :
    gf11R0C0P73.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((999/320),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P74_ok :
    gf11R0C0P74.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((247/80),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P75_ok :
    gf11R0C0P75.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((247/80),(999/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P76_ok :
    gf11R0C0P76.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((999/320),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P77_ok :
    gf11R0C0P77.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((247/80),(999/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P78 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P78_ok :
    gf11R0C0P78.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((247/80),(999/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P79_ok :
    gf11R0C0P79.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((999/320),(101/32)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P80 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P80_ok :
    gf11R0C0P80.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((999/320),(101/32)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P81 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P81_ok :
    gf11R0C0P81.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((999/320),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K6 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P70 (.split 0 gf11R0C0P71 (.split 1 gf11R0C0P72 gf11R0C0P73))) (.split 2 (.split 0 gf11R0C0P74 (.split 1 gf11R0C0P75 gf11R0C0P76)) (.split 1 (.split 0 gf11R0C0P77 gf11R0C0P78) (.split 0 (.split 2 gf11R0C0P79 gf11R0C0P80) gf11R0C0P81))))
theorem gf11R0C0K6_ok : gf11R0C0K6.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := ⟨⟨gf11R0C0P70_ok,⟨gf11R0C0P71_ok,⟨gf11R0C0P72_ok,gf11R0C0P73_ok⟩⟩⟩,⟨⟨gf11R0C0P74_ok,⟨gf11R0C0P75_ok,gf11R0C0P76_ok⟩⟩,⟨⟨gf11R0C0P77_ok,gf11R0C0P78_ok⟩,⟨⟨gf11R0C0P79_ok,gf11R0C0P80_ok⟩,gf11R0C0P81_ok⟩⟩⟩⟩
#print axioms gf11R0C0K6_ok
end HTTrees.SpectralCert
