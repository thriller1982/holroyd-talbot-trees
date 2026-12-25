module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P271 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P271_ok :
    gf11R0C0P271.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((527/160),(269/80)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P272 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P272_ok :
    gf11R0C0P272.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((527/160),(269/80)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P273 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P273_ok :
    gf11R0C0P273.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((527/160),(213/64)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P274 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P274_ok :
    gf11R0C0P274.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((213/64),(269/80)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P275 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P275_ok :
    gf11R0C0P275.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((527/160),(269/80)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P276 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P276_ok :
    gf11R0C0P276.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((527/160),(213/64)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P277 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P277_ok :
    gf11R0C0P277.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((1239229/3200000),(2479741/6400000)),((527/160),(213/64)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P278 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P278_ok :
    gf11R0C0P278.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2479741/6400000),(19383/50000)),((527/160),(213/64)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P279 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P279_ok :
    gf11R0C0P279.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((213/64),(269/80)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P280 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P280_ok :
    gf11R0C0P280.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((527/160),(213/64)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P281 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P281_ok :
    gf11R0C0P281.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((527/160),(213/64)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P282 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P282_ok :
    gf11R0C0P282.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((213/64),(269/80)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P283 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P283_ok :
    gf11R0C0P283.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((213/64),(269/80)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P284 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P284_ok :
    gf11R0C0P284.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((527/160),(269/80)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K21 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P271 (.split 0 gf11R0C0P272 (.split 1 gf11R0C0P273 gf11R0C0P274))) (.split 2 (.split 0 gf11R0C0P275 (.split 1 (.split 2 gf11R0C0P276 (.split 0 gf11R0C0P277 gf11R0C0P278)) gf11R0C0P279)) (.split 0 (.split 1 (.split 2 gf11R0C0P280 gf11R0C0P281) (.split 2 gf11R0C0P282 gf11R0C0P283)) gf11R0C0P284)))
theorem gf11R0C0K21_ok : gf11R0C0K21.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1) := ⟨⟨gf11R0C0P271_ok,⟨gf11R0C0P272_ok,⟨gf11R0C0P273_ok,gf11R0C0P274_ok⟩⟩⟩,⟨⟨gf11R0C0P275_ok,⟨⟨gf11R0C0P276_ok,⟨gf11R0C0P277_ok,gf11R0C0P278_ok⟩⟩,gf11R0C0P279_ok⟩⟩,⟨⟨⟨gf11R0C0P280_ok,gf11R0C0P281_ok⟩,⟨gf11R0C0P282_ok,gf11R0C0P283_ok⟩⟩,gf11R0C0P284_ok⟩⟩⟩
#print axioms gf11R0C0K21_ok
end HTTrees.SpectralCert
