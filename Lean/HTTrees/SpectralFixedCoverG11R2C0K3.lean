module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P33_ok :
    gf11R2C0P33.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P34_ok :
    gf11R2C0P34.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P35_ok :
    gf11R2C0P35.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P36_ok :
    gf11R2C0P36.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P37_ok :
    gf11R2C0P37.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P38_ok :
    gf11R2C0P38.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((30243/80000),(303713/800000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P39_ok :
    gf11R2C0P39.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P40_ok :
    gf11R2C0P40.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K3 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R2C0P33 (.split 1 gf11R2C0P34 gf11R2C0P35)) (.split 0 gf11R2C0P36 (.split 2 gf11R2C0P37 (.split 0 gf11R2C0P38 (.split 1 gf11R2C0P39 gf11R2C0P40)))))
theorem gf11R2C0K3_ok : gf11R2C0K3.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0) := ⟨⟨gf11R2C0P33_ok,⟨gf11R2C0P34_ok,gf11R2C0P35_ok⟩⟩,⟨gf11R2C0P36_ok,⟨gf11R2C0P37_ok,⟨gf11R2C0P38_ok,⟨gf11R2C0P39_ok,gf11R2C0P40_ok⟩⟩⟩⟩⟩
#print axioms gf11R2C0K3_ok
end HTTrees.SpectralCert
