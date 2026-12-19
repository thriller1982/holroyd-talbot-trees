module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P415 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P415_ok :
    gf11R0C0P415.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P416 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P416_ok :
    gf11R0C0P416.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P417 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P417_ok :
    gf11R0C0P417.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((7/2),(571/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P418 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P418_ok :
    gf11R0C0P418.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((571/160),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P419 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P419_ok :
    gf11R0C0P419.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P420 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P420_ok :
    gf11R0C0P420.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K32 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R0C0P415 (.split 2 gf11R0C0P416 (.split 1 gf11R0C0P417 gf11R0C0P418))) (.split 0 gf11R0C0P419 gf11R0C0P420))
theorem gf11R0C0K32_ok : gf11R0C0K32.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R0C0P415_ok,⟨gf11R0C0P416_ok,⟨gf11R0C0P417_ok,gf11R0C0P418_ok⟩⟩⟩,⟨gf11R0C0P419_ok,gf11R0C0P420_ok⟩⟩
#print axioms gf11R0C0K32_ok
end HTTrees.SpectralCert
