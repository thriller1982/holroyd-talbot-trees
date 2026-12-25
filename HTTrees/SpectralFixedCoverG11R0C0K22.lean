module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P285 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P285_ok :
    gf11R0C0P285.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((129/40),(1043/320)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P286 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P286_ok :
    gf11R0C0P286.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((129/40),(1043/320)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P287 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P287_ok :
    gf11R0C0P287.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1043/320),(527/160)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P288 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P288_ok :
    gf11R0C0P288.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1043/320),(527/160)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P289 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P289_ok :
    gf11R0C0P289.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((129/40),(527/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P290 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P290_ok :
    gf11R0C0P290.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((129/40),(527/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P291 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P291_ok :
    gf11R0C0P291.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((129/40),(527/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P292 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P292_ok :
    gf11R0C0P292.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((527/160),(213/64)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P293 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P293_ok :
    gf11R0C0P293.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((527/160),(213/64)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P294 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P294_ok :
    gf11R0C0P294.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((213/64),(269/80)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P295 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P295_ok :
    gf11R0C0P295.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((213/64),(269/80)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P296 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P296_ok :
    gf11R0C0P296.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((527/160),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P297 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P297_ok :
    gf11R0C0P297.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((527/160),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P298 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P298_ok :
    gf11R0C0P298.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((527/160),(269/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K22 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R0C0P285 gf11R0C0P286) (.split 2 gf11R0C0P287 gf11R0C0P288)) gf11R0C0P289) gf11R0C0P290) gf11R0C0P291) (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R0C0P292 gf11R0C0P293) (.split 2 gf11R0C0P294 gf11R0C0P295)) gf11R0C0P296) gf11R0C0P297) gf11R0C0P298))
theorem gf11R0C0K22_ok : gf11R0C0K22.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2) := ⟨⟨⟨⟨⟨⟨gf11R0C0P285_ok,gf11R0C0P286_ok⟩,⟨gf11R0C0P287_ok,gf11R0C0P288_ok⟩⟩,gf11R0C0P289_ok⟩,gf11R0C0P290_ok⟩,gf11R0C0P291_ok⟩,⟨⟨⟨⟨⟨gf11R0C0P292_ok,gf11R0C0P293_ok⟩,⟨gf11R0C0P294_ok,gf11R0C0P295_ok⟩⟩,gf11R0C0P296_ok⟩,gf11R0C0P297_ok⟩,gf11R0C0P298_ok⟩⟩
#print axioms gf11R0C0K22_ok
end HTTrees.SpectralCert
