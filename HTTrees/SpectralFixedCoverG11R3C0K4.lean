module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C0P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P59_ok :
    gf11R3C0P59.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P60_ok :
    gf11R3C0P60.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((151/40),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P61_ok :
    gf11R3C0P61.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((151/40),(313/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P62_ok :
    gf11R3C0P62.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P63_ok :
    gf11R3C0P63.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((313/80),(81/20)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P64_ok :
    gf11R3C0P64.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((313/80),(81/20)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P65_ok :
    gf11R3C0P65.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P66_ok :
    gf11R3C0P66.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P67_ok :
    gf11R3C0P67.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P68_ok :
    gf11R3C0P68.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(123/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P69_ok :
    gf11R3C0P69.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((123/32),(313/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P70_ok :
    gf11R3C0P70.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P71 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C0P71_ok :
    gf11R3C0P71.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2) := by
  change skipG11 (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P72_ok :
    gf11R3C0P72.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P73_ok :
    gf11R3C0P73.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((313/80),(81/20)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P74_ok :
    gf11R3C0P74.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(637/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P75_ok :
    gf11R3C0P75.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((637/160),(81/20)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C0K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 2 gf11R3C0P59 (.split 0 gf11R3C0P60 gf11R3C0P61)) (.split 2 gf11R3C0P62 (.split 0 gf11R3C0P63 gf11R3C0P64))) (.split 1 (.split 2 (.split 0 gf11R3C0P65 gf11R3C0P66) (.split 0 (.split 2 gf11R3C0P67 (.split 1 gf11R3C0P68 gf11R3C0P69)) (.split 2 gf11R3C0P70 gf11R3C0P71))) (.split 2 gf11R3C0P72 (.split 0 gf11R3C0P73 (.split 1 gf11R3C0P74 gf11R3C0P75)))))
theorem gf11R3C0K4_ok : gf11R3C0K4.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1) := ⟨⟨⟨gf11R3C0P59_ok,⟨gf11R3C0P60_ok,gf11R3C0P61_ok⟩⟩,⟨gf11R3C0P62_ok,⟨gf11R3C0P63_ok,gf11R3C0P64_ok⟩⟩⟩,⟨⟨⟨gf11R3C0P65_ok,gf11R3C0P66_ok⟩,⟨⟨gf11R3C0P67_ok,⟨gf11R3C0P68_ok,gf11R3C0P69_ok⟩⟩,⟨gf11R3C0P70_ok,gf11R3C0P71_ok⟩⟩⟩,⟨gf11R3C0P72_ok,⟨gf11R3C0P73_ok,⟨gf11R3C0P74_ok,gf11R3C0P75_ok⟩⟩⟩⟩⟩
#print axioms gf11R3C0K4_ok
end HTTrees.SpectralCert
