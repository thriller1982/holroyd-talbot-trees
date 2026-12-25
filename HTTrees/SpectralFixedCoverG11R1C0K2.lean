module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P21_ok :
    gf11R1C0P21.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P22_ok :
    gf11R1C0P22.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P23_ok :
    gf11R1C0P23.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P24_ok :
    gf11R1C0P24.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P25_ok :
    gf11R1C0P25.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(483/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P26_ok :
    gf11R1C0P26.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(191/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P27_ok :
    gf11R1C0P27.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((191/64),(483/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P28_ok :
    gf11R1C0P28.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((483/160),(247/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P29_ok :
    gf11R1C0P29.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((483/160),(247/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P30_ok :
    gf11R1C0P30.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((483/160),(247/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P31_ok :
    gf11R1C0P31.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((483/160),(247/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P32_ok :
    gf11R1C0P32.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((483/160),(977/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P33_ok :
    gf11R1C0P33.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((977/320),(247/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P34 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P34_ok :
    gf11R1C0P34.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((977/320),(247/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P35 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P35_ok :
    gf11R1C0P35.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((483/160),(247/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K2 : Cover (Fin 3) Bool := (.split 0 (.split 0 gf11R1C0P21 (.split 1 gf11R1C0P22 gf11R1C0P23)) (.split 1 (.split 0 gf11R1C0P24 (.split 2 gf11R1C0P25 (.split 1 gf11R1C0P26 gf11R1C0P27))) (.split 0 (.split 2 gf11R1C0P28 gf11R1C0P29) (.split 2 (.split 0 gf11R1C0P30 gf11R1C0P31) (.split 0 (.split 1 gf11R1C0P32 (.split 2 gf11R1C0P33 gf11R1C0P34)) gf11R1C0P35)))))
theorem gf11R1C0K2_ok : gf11R1C0K2.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := ⟨⟨gf11R1C0P21_ok,⟨gf11R1C0P22_ok,gf11R1C0P23_ok⟩⟩,⟨⟨gf11R1C0P24_ok,⟨gf11R1C0P25_ok,⟨gf11R1C0P26_ok,gf11R1C0P27_ok⟩⟩⟩,⟨⟨gf11R1C0P28_ok,gf11R1C0P29_ok⟩,⟨⟨gf11R1C0P30_ok,gf11R1C0P31_ok⟩,⟨⟨gf11R1C0P32_ok,⟨gf11R1C0P33_ok,gf11R1C0P34_ok⟩⟩,gf11R1C0P35_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C0K2_ok
end HTTrees.SpectralCert
