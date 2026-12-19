module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P463 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P463_ok :
    gf11R0C0P463.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P464 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P464_ok :
    gf11R0C0P464.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P465 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P465_ok :
    gf11R0C0P465.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P466 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P466_ok :
    gf11R0C0P466.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P467 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P467_ok :
    gf11R0C0P467.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((151/40),(123/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P468 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P468_ok :
    gf11R0C0P468.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((151/40),(123/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P469 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P469_ok :
    gf11R0C0P469.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((123/32),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P470 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P470_ok :
    gf11R0C0P470.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P471 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P471_ok :
    gf11R0C0P471.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K36 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R0C0P463 gf11R0C0P464) (.split 1 (.split 0 gf11R0C0P465 (.split 2 gf11R0C0P466 (.split 1 (.split 0 gf11R0C0P467 gf11R0C0P468) gf11R0C0P469))) (.split 0 gf11R0C0P470 gf11R0C0P471)))
theorem gf11R0C0K36_ok : gf11R0C0K36.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) := ⟨⟨gf11R0C0P463_ok,gf11R0C0P464_ok⟩,⟨⟨gf11R0C0P465_ok,⟨gf11R0C0P466_ok,⟨⟨gf11R0C0P467_ok,gf11R0C0P468_ok⟩,gf11R0C0P469_ok⟩⟩⟩,⟨gf11R0C0P470_ok,gf11R0C0P471_ok⟩⟩⟩
#print axioms gf11R0C0K36_ok
end HTTrees.SpectralCert
