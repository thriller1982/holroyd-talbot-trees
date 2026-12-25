module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P31_ok :
    gf11R0C0P31.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P32_ok :
    gf11R0C0P32.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P33_ok :
    gf11R0C0P33.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P34_ok :
    gf11R0C0P34.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P35_ok :
    gf11R0C0P35.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P36_ok :
    gf11R0C0P36.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P37_ok :
    gf11R0C0P37.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R0C0P31 (.split 1 gf11R0C0P32 gf11R0C0P33)) (.split 0 gf11R0C0P34 (.split 2 gf11R0C0P35 (.split 1 gf11R0C0P36 gf11R0C0P37))))
theorem gf11R0C0K2_ok : gf11R0C0K2.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := ⟨⟨gf11R0C0P31_ok,⟨gf11R0C0P32_ok,gf11R0C0P33_ok⟩⟩,⟨gf11R0C0P34_ok,⟨gf11R0C0P35_ok,⟨gf11R0C0P36_ok,gf11R0C0P37_ok⟩⟩⟩⟩
#print axioms gf11R0C0K2_ok
end HTTrees.SpectralCert
