module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P157 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P157_ok :
    gf11R0C0P157.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((101/32),(1021/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P158 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P158_ok :
    gf11R0C0P158.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((101/32),(1021/320)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P159 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P159_ok :
    gf11R0C0P159.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((1021/320),(129/40)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P160 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P160_ok :
    gf11R0C0P160.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((1021/320),(129/40)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P161 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P161_ok :
    gf11R0C0P161.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((101/32),(129/40)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P162 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P162_ok :
    gf11R0C0P162.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P163 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P163_ok :
    gf11R0C0P163.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P164 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P164_ok :
    gf11R0C0P164.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K12 : Cover (Fin 3) Bool := (.split 0 (.split 2 (.split 0 (.split 2 (.split 1 (.split 0 gf11R0C0P157 gf11R0C0P158) (.split 0 gf11R0C0P159 gf11R0C0P160)) gf11R0C0P161) gf11R0C0P162) gf11R0C0P163) gf11R0C0P164)
theorem gf11R0C0K12_ok : gf11R0C0K12.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2) := ⟨⟨⟨⟨⟨⟨gf11R0C0P157_ok,gf11R0C0P158_ok⟩,⟨gf11R0C0P159_ok,gf11R0C0P160_ok⟩⟩,gf11R0C0P161_ok⟩,gf11R0C0P162_ok⟩,gf11R0C0P163_ok⟩,gf11R0C0P164_ok⟩
#print axioms gf11R0C0K12_ok
end HTTrees.SpectralCert
