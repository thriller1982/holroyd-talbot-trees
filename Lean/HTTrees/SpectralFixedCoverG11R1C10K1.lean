module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P24 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P24_ok :
    gf11R1C10P24.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P25 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P25_ok :
    gf11R1C10P25.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P26_ok :
    gf11R1C10P26.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P27_ok :
    gf11R1C10P27.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P28_ok :
    gf11R1C10P28.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P29_ok :
    gf11R1C10P29.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P30_ok :
    gf11R1C10P30.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P31_ok :
    gf11R1C10P31.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P32_ok :
    gf11R1C10P32.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R1C10P24 (.split 0 (.split 1 gf11R1C10P25 gf11R1C10P26) gf11R1C10P27)) (.split 0 (.split 1 (.split 0 gf11R1C10P28 gf11R1C10P29) gf11R1C10P30) (.split 1 gf11R1C10P31 gf11R1C10P32)))
theorem gf11R1C10K1_ok : gf11R1C10K1.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0) := ⟨⟨gf11R1C10P24_ok,⟨⟨gf11R1C10P25_ok,gf11R1C10P26_ok⟩,gf11R1C10P27_ok⟩⟩,⟨⟨⟨gf11R1C10P28_ok,gf11R1C10P29_ok⟩,gf11R1C10P30_ok⟩,⟨gf11R1C10P31_ok,gf11R1C10P32_ok⟩⟩⟩
#print axioms gf11R1C10K1_ok
end HTTrees.SpectralCert
