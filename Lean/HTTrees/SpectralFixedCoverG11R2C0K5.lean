module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P50_ok :
    gf11R2C0P50.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P51_ok :
    gf11R2C0P51.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P52_ok :
    gf11R2C0P52.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P53_ok :
    gf11R2C0P53.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P54 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P54_ok :
    gf11R2C0P54.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P55 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P55_ok :
    gf11R2C0P55.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P56_ok :
    gf11R2C0P56.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P57_ok :
    gf11R2C0P57.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(269/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P58_ok :
    gf11R2C0P58.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(213/64)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P59_ok :
    gf11R2C0P59.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((213/64),(269/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P60 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P60_ok :
    gf11R2C0P60.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((213/64),(269/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P61_ok :
    gf11R2C0P61.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(213/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P62_ok :
    gf11R2C0P62.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((213/64),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P63 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P63_ok :
    gf11R2C0P63.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((213/64),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P64 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P64_ok :
    gf11R2C0P64.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P65 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P65_ok :
    gf11R2C0P65.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K5 : Cover (Fin 3) Bool := (.split 1 (.split 2 (.split 0 gf11R2C0P50 (.split 2 gf11R2C0P51 gf11R2C0P52)) (.split 0 (.split 2 gf11R2C0P53 gf11R2C0P54) gf11R2C0P55)) (.split 2 (.split 0 gf11R2C0P56 (.split 2 gf11R2C0P57 (.split 1 gf11R2C0P58 (.split 0 gf11R2C0P59 gf11R2C0P60)))) (.split 0 (.split 2 (.split 1 gf11R2C0P61 (.split 0 gf11R2C0P62 gf11R2C0P63)) gf11R2C0P64) gf11R2C0P65)))
theorem gf11R2C0K5_ok : gf11R2C0K5.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R2C0P50_ok,⟨gf11R2C0P51_ok,gf11R2C0P52_ok⟩⟩,⟨⟨gf11R2C0P53_ok,gf11R2C0P54_ok⟩,gf11R2C0P55_ok⟩⟩,⟨⟨gf11R2C0P56_ok,⟨gf11R2C0P57_ok,⟨gf11R2C0P58_ok,⟨gf11R2C0P59_ok,gf11R2C0P60_ok⟩⟩⟩⟩,⟨⟨⟨gf11R2C0P61_ok,⟨gf11R2C0P62_ok,gf11R2C0P63_ok⟩⟩,gf11R2C0P64_ok⟩,gf11R2C0P65_ok⟩⟩⟩
#print axioms gf11R2C0K5_ok
end HTTrees.SpectralCert
