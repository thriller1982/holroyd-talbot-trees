module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P181 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P181_ok :
    gf11R2C0P181.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((291/80),(593/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P182 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P182_ok :
    gf11R2C0P182.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((291/80),(593/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P183 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P183_ok :
    gf11R2C0P183.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((291/80),(593/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P184 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P184_ok :
    gf11R2C0P184.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((291/80),(593/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P185 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P185_ok :
    gf11R2C0P185.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((291/80),(593/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P186 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P186_ok :
    gf11R2C0P186.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((593/160),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P187 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P187_ok :
    gf11R2C0P187.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((593/160),(151/40)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P188 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P188_ok :
    gf11R2C0P188.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((593/160),(151/40)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P189 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P189_ok :
    gf11R2C0P189.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((593/160),(151/40)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P190 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P190_ok :
    gf11R2C0P190.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((291/80),(593/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P191 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P191_ok :
    gf11R2C0P191.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((291/80),(593/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P192 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P192_ok :
    gf11R2C0P192.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((291/80),(593/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P193 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P193_ok :
    gf11R2C0P193.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((291/80),(593/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P194 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P194_ok :
    gf11R2C0P194.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((593/160),(151/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P195 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P195_ok :
    gf11R2C0P195.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((593/160),(151/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P196 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P196_ok :
    gf11R2C0P196.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((593/160),(151/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P197 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R2C0P197_ok :
    gf11R2C0P197.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((291/80),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K14 : Cover (Fin 3) Bool := (.split 2 (.split 1 (.split 0 gf11R2C0P181 (.split 2 gf11R2C0P182 (.split 0 (.split 2 gf11R2C0P183 gf11R2C0P184) gf11R2C0P185))) (.split 0 gf11R2C0P186 (.split 2 gf11R2C0P187 (.split 0 gf11R2C0P188 gf11R2C0P189)))) (.split 0 (.split 1 (.split 2 (.split 0 (.split 2 gf11R2C0P190 gf11R2C0P191) gf11R2C0P192) gf11R2C0P193) (.split 2 (.split 0 gf11R2C0P194 gf11R2C0P195) gf11R2C0P196)) gf11R2C0P197))
theorem gf11R2C0K14_ok : gf11R2C0K14.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := ⟨⟨⟨gf11R2C0P181_ok,⟨gf11R2C0P182_ok,⟨⟨gf11R2C0P183_ok,gf11R2C0P184_ok⟩,gf11R2C0P185_ok⟩⟩⟩,⟨gf11R2C0P186_ok,⟨gf11R2C0P187_ok,⟨gf11R2C0P188_ok,gf11R2C0P189_ok⟩⟩⟩⟩,⟨⟨⟨⟨⟨gf11R2C0P190_ok,gf11R2C0P191_ok⟩,gf11R2C0P192_ok⟩,gf11R2C0P193_ok⟩,⟨⟨gf11R2C0P194_ok,gf11R2C0P195_ok⟩,gf11R2C0P196_ok⟩⟩,gf11R2C0P197_ok⟩⟩
#print axioms gf11R2C0K14_ok
end HTTrees.SpectralCert
