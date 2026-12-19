module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P17_ok :
    gf11R1C0P17.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P18_ok :
    gf11R1C0P18.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P19_ok :
    gf11R1C0P19.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P20_ok :
    gf11R1C0P20.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K1 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R1C0P17 gf11R1C0P18) (.split 1 gf11R1C0P19 gf11R1C0P20))
theorem gf11R1C0K1_ok : gf11R1C0K1.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0) := ⟨⟨gf11R1C0P17_ok,gf11R1C0P18_ok⟩,⟨gf11R1C0P19_ok,gf11R1C0P20_ok⟩⟩
#print axioms gf11R1C0K1_ok
end HTTrees.SpectralCert
