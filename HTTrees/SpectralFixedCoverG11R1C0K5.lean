module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P57_ok :
    gf11R1C0P57.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(101/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P58_ok :
    gf11R1C0P58.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(999/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P59_ok :
    gf11R1C0P59.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((999/320),(101/32)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P60_ok :
    gf11R1C0P60.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((999/320),(101/32)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P61 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P61_ok :
    gf11R1C0P61.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((999/320),(101/32)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P62_ok :
    gf11R1C0P62.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(999/320)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P63 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P63_ok :
    gf11R1C0P63.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(999/320)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P64_ok :
    gf11R1C0P64.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((999/320),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P65 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P65_ok :
    gf11R1C0P65.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((999/320),(101/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P66 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P66_ok :
    gf11R1C0P66.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((999/320),(101/32)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P67 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P67_ok :
    gf11R1C0P67.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K5 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R1C0P57 (.split 1 gf11R1C0P58 (.split 2 gf11R1C0P59 (.split 0 gf11R1C0P60 gf11R1C0P61)))) (.split 0 (.split 1 (.split 2 gf11R1C0P62 gf11R1C0P63) (.split 2 (.split 0 gf11R1C0P64 gf11R1C0P65) gf11R1C0P66)) gf11R1C0P67))
theorem gf11R1C0K5_ok : gf11R1C0K5.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0).splitLo 1) := ⟨⟨gf11R1C0P57_ok,⟨gf11R1C0P58_ok,⟨gf11R1C0P59_ok,⟨gf11R1C0P60_ok,gf11R1C0P61_ok⟩⟩⟩⟩,⟨⟨⟨gf11R1C0P62_ok,gf11R1C0P63_ok⟩,⟨⟨gf11R1C0P64_ok,gf11R1C0P65_ok⟩,gf11R1C0P66_ok⟩⟩,gf11R1C0P67_ok⟩⟩
#print axioms gf11R1C0K5_ok
end HTTrees.SpectralCert
