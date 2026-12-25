module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C2P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P23_ok :
    gf11R0C2P23.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P24_ok :
    gf11R0C2P24.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P25_ok :
    gf11R0C2P25.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P26_ok :
    gf11R0C2P26.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P27_ok :
    gf11R0C2P27.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P28_ok :
    gf11R0C2P28.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((483/160),(247/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P29_ok :
    gf11R0C2P29.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((483/160),(247/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P30_ok :
    gf11R0C2P30.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P31_ok :
    gf11R0C2P31.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P32_ok :
    gf11R0C2P32.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P33_ok :
    gf11R0C2P33.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(101/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P34_ok :
    gf11R0C2P34.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((101/32),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P35_ok :
    gf11R0C2P35.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P36 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C2P36_ok :
    gf11R0C2P36.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C2P37_ok :
    gf11R0C2P37.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (11/25) (133/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C2P38 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C2P38_ok :
    gf11R0C2P38.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C2K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R0C2P23 (.split 0 gf11R0C2P24 gf11R0C2P25)) (.split 1 (.split 0 gf11R0C2P26 (.split 1 gf11R0C2P27 (.split 2 gf11R0C2P28 gf11R0C2P29))) (.split 0 (.split 2 gf11R0C2P30 (.split 1 gf11R0C2P31 gf11R0C2P32)) (.split 2 (.split 1 gf11R0C2P33 gf11R0C2P34) (.split 1 (.split 0 gf11R0C2P35 gf11R0C2P36) (.split 0 gf11R0C2P37 gf11R0C2P38))))))
theorem gf11R0C2K2_ok : gf11R0C2K2.valid (fun B w=>(gf11TightChecker (dualRow 0) (11/25) (133/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) := ⟨⟨gf11R0C2P23_ok,⟨gf11R0C2P24_ok,gf11R0C2P25_ok⟩⟩,⟨⟨gf11R0C2P26_ok,⟨gf11R0C2P27_ok,⟨gf11R0C2P28_ok,gf11R0C2P29_ok⟩⟩⟩,⟨⟨gf11R0C2P30_ok,⟨gf11R0C2P31_ok,gf11R0C2P32_ok⟩⟩,⟨⟨gf11R0C2P33_ok,gf11R0C2P34_ok⟩,⟨⟨gf11R0C2P35_ok,gf11R0C2P36_ok⟩,⟨gf11R0C2P37_ok,gf11R0C2P38_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R0C2K2_ok
end HTTrees.SpectralCert
