module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P451 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P451_ok :
    gf11R1C0P451.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P452 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P452_ok :
    gf11R1C0P452.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P453 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P453_ok :
    gf11R1C0P453.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P454 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P454_ok :
    gf11R1C0P454.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(123/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P455 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P455_ok :
    gf11R1C0P455.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((123/32),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P456 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P456_ok :
    gf11R1C0P456.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(123/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P457 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P457_ok :
    gf11R1C0P457.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((123/32),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P458 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P458_ok :
    gf11R1C0P458.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((151/40),(123/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P459 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P459_ok :
    gf11R1C0P459.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((151/40),(123/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P460 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P460_ok :
    gf11R1C0P460.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((151/40),(123/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P461 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P461_ok :
    gf11R1C0P461.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((123/32),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P462 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P462_ok :
    gf11R1C0P462.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((123/32),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P463 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P463_ok :
    gf11R1C0P463.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P464 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P464_ok :
    gf11R1C0P464.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(81/20)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P465 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P465_ok :
    gf11R1C0P465.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(637/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P466 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P466_ok :
    gf11R1C0P466.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((637/160),(81/20)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K31 : Cover (Fin 3) Bool := (.split 0 (.split 1 gf11R1C0P451 gf11R1C0P452) (.split 1 (.split 0 (.split 2 gf11R1C0P453 (.split 1 gf11R1C0P454 gf11R1C0P455)) (.split 2 (.split 1 gf11R1C0P456 gf11R1C0P457) (.split 1 (.split 0 (.split 2 gf11R1C0P458 gf11R1C0P459) gf11R1C0P460) (.split 0 gf11R1C0P461 gf11R1C0P462)))) (.split 0 gf11R1C0P463 (.split 2 gf11R1C0P464 (.split 1 gf11R1C0P465 gf11R1C0P466)))))
theorem gf11R1C0K31_ok : gf11R1C0K31.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) := ⟨⟨gf11R1C0P451_ok,gf11R1C0P452_ok⟩,⟨⟨⟨gf11R1C0P453_ok,⟨gf11R1C0P454_ok,gf11R1C0P455_ok⟩⟩,⟨⟨gf11R1C0P456_ok,gf11R1C0P457_ok⟩,⟨⟨⟨gf11R1C0P458_ok,gf11R1C0P459_ok⟩,gf11R1C0P460_ok⟩,⟨gf11R1C0P461_ok,gf11R1C0P462_ok⟩⟩⟩⟩,⟨gf11R1C0P463_ok,⟨gf11R1C0P464_ok,⟨gf11R1C0P465_ok,gf11R1C0P466_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C0K31_ok
end HTTrees.SpectralCert
