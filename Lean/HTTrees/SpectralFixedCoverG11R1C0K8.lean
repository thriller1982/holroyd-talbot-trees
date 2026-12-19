module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P95 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P95_ok :
    gf11R1C0P95.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P96 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P96_ok :
    gf11R1C0P96.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P97 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P97_ok :
    gf11R1C0P97.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((30243/80000),(303713/800000)),((129/40),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P98 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P98_ok :
    gf11R1C0P98.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P99 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P99_ok :
    gf11R1C0P99.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P100 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P100_ok :
    gf11R1C0P100.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P101 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P101_ok :
    gf11R1C0P101.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P102 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P102_ok :
    gf11R1C0P102.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((30243/80000),(303713/800000)),((269/80),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P103 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P103_ok :
    gf11R1C0P103.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P104 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P104_ok :
    gf11R1C0P104.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((303713/800000),(76249/200000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K8 : Cover (Fin 3) Bool := (.split 1 (.split 0 gf11R1C0P95 (.split 2 gf11R1C0P96 (.split 0 gf11R1C0P97 (.split 1 gf11R1C0P98 gf11R1C0P99)))) (.split 0 gf11R1C0P100 (.split 2 gf11R1C0P101 (.split 0 gf11R1C0P102 (.split 1 gf11R1C0P103 gf11R1C0P104)))))
theorem gf11R1C0K8_ok : gf11R1C0K8.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 0) := ⟨⟨gf11R1C0P95_ok,⟨gf11R1C0P96_ok,⟨gf11R1C0P97_ok,⟨gf11R1C0P98_ok,gf11R1C0P99_ok⟩⟩⟩⟩,⟨gf11R1C0P100_ok,⟨gf11R1C0P101_ok,⟨gf11R1C0P102_ok,⟨gf11R1C0P103_ok,gf11R1C0P104_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C0K8_ok
end HTTrees.SpectralCert
