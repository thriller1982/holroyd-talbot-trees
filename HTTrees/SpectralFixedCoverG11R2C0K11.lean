module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P145 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P145_ok :
    gf11R2C0P145.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((7/2),(571/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P146 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P146_ok :
    gf11R2C0P146.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((7/2),(571/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P147 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P147_ok :
    gf11R2C0P147.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((7/2),(571/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P148 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P148_ok :
    gf11R2C0P148.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((7/2),(571/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P149 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P149_ok :
    gf11R2C0P149.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P150 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P150_ok :
    gf11R2C0P150.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P151 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P151_ok :
    gf11R2C0P151.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P152 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P152_ok :
    gf11R2C0P152.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((7/2),(571/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P153 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P153_ok :
    gf11R2C0P153.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((7/2),(571/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P154 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P154_ok :
    gf11R2C0P154.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((7/2),(571/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P155 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P155_ok :
    gf11R2C0P155.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((7/2),(571/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P156 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P156_ok :
    gf11R2C0P156.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((7/2),(571/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P157 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P157_ok :
    gf11R2C0P157.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P158 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P158_ok :
    gf11R2C0P158.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((571/160),(291/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P159 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P159_ok :
    gf11R2C0P159.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P160 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P160_ok :
    gf11R2C0P160.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((571/160),(291/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P161 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P161_ok :
    gf11R2C0P161.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((571/160),(291/80)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K11 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 2 gf11R2C0P145 (.split 0 gf11R2C0P146 (.split 2 gf11R2C0P147 gf11R2C0P148))) (.split 2 gf11R2C0P149 (.split 0 gf11R2C0P150 gf11R2C0P151))) (.split 1 (.split 2 (.split 0 gf11R2C0P152 gf11R2C0P153) (.split 0 (.split 2 gf11R2C0P154 gf11R2C0P155) gf11R2C0P156)) (.split 2 (.split 0 gf11R2C0P157 gf11R2C0P158) (.split 0 (.split 2 gf11R2C0P159 gf11R2C0P160) gf11R2C0P161))))
theorem gf11R2C0K11_ok : gf11R2C0K11.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := ⟨⟨⟨gf11R2C0P145_ok,⟨gf11R2C0P146_ok,⟨gf11R2C0P147_ok,gf11R2C0P148_ok⟩⟩⟩,⟨gf11R2C0P149_ok,⟨gf11R2C0P150_ok,gf11R2C0P151_ok⟩⟩⟩,⟨⟨⟨gf11R2C0P152_ok,gf11R2C0P153_ok⟩,⟨⟨gf11R2C0P154_ok,gf11R2C0P155_ok⟩,gf11R2C0P156_ok⟩⟩,⟨⟨gf11R2C0P157_ok,gf11R2C0P158_ok⟩,⟨⟨gf11R2C0P159_ok,gf11R2C0P160_ok⟩,gf11R2C0P161_ok⟩⟩⟩⟩
#print axioms gf11R2C0K11_ok
end HTTrees.SpectralCert
