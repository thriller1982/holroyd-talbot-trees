module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P355 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P355_ok :
    gf11R0C0P355.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((269/80),(549/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P356 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P356_ok :
    gf11R0C0P356.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P357 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P357_ok :
    gf11R0C0P357.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((269/80),(549/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P358 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P358_ok :
    gf11R0C0P358.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((269/80),(1087/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P359 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P359_ok :
    gf11R0C0P359.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((1087/320),(549/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P360 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P360_ok :
    gf11R0C0P360.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((269/80),(1087/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P361 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P361_ok :
    gf11R0C0P361.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((269/80),(1087/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P362 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P362_ok :
    gf11R0C0P362.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((1087/320),(549/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P363 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P363_ok :
    gf11R0C0P363.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((1087/320),(549/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P364 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P364_ok :
    gf11R0C0P364.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((549/160),(7/2)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P365 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P365_ok :
    gf11R0C0P365.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P366 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P366_ok :
    gf11R0C0P366.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((549/160),(7/2)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P367 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P367_ok :
    gf11R0C0P367.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((549/160),(1109/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P368 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P368_ok :
    gf11R0C0P368.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((549/160),(1109/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P369 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P369_ok :
    gf11R0C0P369.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((1109/320),(7/2)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K27 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R0C0P355 (.split 0 (.split 2 gf11R0C0P356 gf11R0C0P357) (.split 2 (.split 1 gf11R0C0P358 gf11R0C0P359) (.split 1 (.split 0 gf11R0C0P360 gf11R0C0P361) (.split 0 gf11R0C0P362 gf11R0C0P363))))) (.split 2 gf11R0C0P364 (.split 0 gf11R0C0P365 (.split 2 gf11R0C0P366 (.split 1 (.split 0 gf11R0C0P367 gf11R0C0P368) gf11R0C0P369)))))
theorem gf11R0C0K27_ok : gf11R0C0K27.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 0) := ⟨⟨gf11R0C0P355_ok,⟨⟨gf11R0C0P356_ok,gf11R0C0P357_ok⟩,⟨⟨gf11R0C0P358_ok,gf11R0C0P359_ok⟩,⟨⟨gf11R0C0P360_ok,gf11R0C0P361_ok⟩,⟨gf11R0C0P362_ok,gf11R0C0P363_ok⟩⟩⟩⟩⟩,⟨gf11R0C0P364_ok,⟨gf11R0C0P365_ok,⟨gf11R0C0P366_ok,⟨⟨gf11R0C0P367_ok,gf11R0C0P368_ok⟩,gf11R0C0P369_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C0K27_ok
end HTTrees.SpectralCert
