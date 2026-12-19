module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P387 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P387_ok :
    gf11R0C0P387.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P388 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P388_ok :
    gf11R0C0P388.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(7/2)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P389 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P389_ok :
    gf11R0C0P389.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((549/160),(1109/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P390 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P390_ok :
    gf11R0C0P390.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((549/160),(1109/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P391 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P391_ok :
    gf11R0C0P391.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((1109/320),(7/2)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P392 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P392_ok :
    gf11R0C0P392.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((549/160),(1109/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P393 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P393_ok :
    gf11R0C0P393.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((549/160),(1109/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P394 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P394_ok :
    gf11R0C0P394.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1109/320),(7/2)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P395 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P395_ok :
    gf11R0C0P395.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P396 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P396_ok :
    gf11R0C0P396.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K29 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R0C0P387 (.split 2 gf11R0C0P388 (.split 1 (.split 0 gf11R0C0P389 gf11R0C0P390) gf11R0C0P391))) (.split 0 (.split 2 (.split 1 (.split 0 gf11R0C0P392 gf11R0C0P393) gf11R0C0P394) gf11R0C0P395) gf11R0C0P396))
theorem gf11R0C0K29_ok : gf11R0C0K29.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := ⟨⟨gf11R0C0P387_ok,⟨gf11R0C0P388_ok,⟨⟨gf11R0C0P389_ok,gf11R0C0P390_ok⟩,gf11R0C0P391_ok⟩⟩⟩,⟨⟨⟨⟨gf11R0C0P392_ok,gf11R0C0P393_ok⟩,gf11R0C0P394_ok⟩,gf11R0C0P395_ok⟩,gf11R0C0P396_ok⟩⟩
#print axioms gf11R0C0K29_ok
end HTTrees.SpectralCert
