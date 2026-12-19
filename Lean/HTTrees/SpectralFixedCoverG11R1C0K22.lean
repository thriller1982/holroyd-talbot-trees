module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P308 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P308_ok :
    gf11R1C0P308.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((269/80),(549/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P309 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P309_ok :
    gf11R1C0P309.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((269/80),(549/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P310 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P310_ok :
    gf11R1C0P310.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((269/80),(1087/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P311 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P311_ok :
    gf11R1C0P311.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((1087/320),(549/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P312 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P312_ok :
    gf11R1C0P312.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((269/80),(549/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P313 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P313_ok :
    gf11R1C0P313.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((269/80),(1087/320)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P314 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P314_ok :
    gf11R1C0P314.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((1239229/3200000),(2479741/6400000)),((269/80),(1087/320)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P315 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P315_ok :
    gf11R1C0P315.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((2479741/6400000),(19383/50000)),((269/80),(1087/320)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P316 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P316_ok :
    gf11R1C0P316.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((1087/320),(549/160)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P317 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P317_ok :
    gf11R1C0P317.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((1087/320),(549/160)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P318 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P318_ok :
    gf11R1C0P318.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((269/80),(1087/320)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P319 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P319_ok :
    gf11R1C0P319.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((269/80),(1087/320)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P320 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P320_ok :
    gf11R1C0P320.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1087/320),(549/160)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P321 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P321_ok :
    gf11R1C0P321.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1087/320),(549/160)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P322 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P322_ok :
    gf11R1C0P322.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((269/80),(549/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P323 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P323_ok :
    gf11R1C0P323.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((269/80),(1087/320)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P324 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P324_ok :
    gf11R1C0P324.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((269/80),(1087/320)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P325 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P325_ok :
    gf11R1C0P325.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1087/320),(549/160)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P326 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P326_ok :
    gf11R1C0P326.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1087/320),(549/160)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P327 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P327_ok :
    gf11R1C0P327.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((269/80),(549/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P328 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P328_ok :
    gf11R1C0P328.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((269/80),(549/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P329 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P329_ok :
    gf11R1C0P329.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((269/80),(549/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K22 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 2 gf11R1C0P308 (.split 0 gf11R1C0P309 (.split 1 gf11R1C0P310 gf11R1C0P311))) (.split 2 (.split 0 gf11R1C0P312 (.split 1 (.split 2 gf11R1C0P313 (.split 0 gf11R1C0P314 gf11R1C0P315)) (.split 2 gf11R1C0P316 gf11R1C0P317))) (.split 0 (.split 1 (.split 2 gf11R1C0P318 gf11R1C0P319) (.split 2 gf11R1C0P320 gf11R1C0P321)) gf11R1C0P322))) (.split 0 (.split 2 (.split 0 (.split 1 (.split 2 gf11R1C0P323 gf11R1C0P324) (.split 2 gf11R1C0P325 gf11R1C0P326)) gf11R1C0P327) gf11R1C0P328) gf11R1C0P329))
theorem gf11R1C0K22_ok : gf11R1C0K22.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := ⟨⟨⟨gf11R1C0P308_ok,⟨gf11R1C0P309_ok,⟨gf11R1C0P310_ok,gf11R1C0P311_ok⟩⟩⟩,⟨⟨gf11R1C0P312_ok,⟨⟨gf11R1C0P313_ok,⟨gf11R1C0P314_ok,gf11R1C0P315_ok⟩⟩,⟨gf11R1C0P316_ok,gf11R1C0P317_ok⟩⟩⟩,⟨⟨⟨gf11R1C0P318_ok,gf11R1C0P319_ok⟩,⟨gf11R1C0P320_ok,gf11R1C0P321_ok⟩⟩,gf11R1C0P322_ok⟩⟩⟩,⟨⟨⟨⟨⟨gf11R1C0P323_ok,gf11R1C0P324_ok⟩,⟨gf11R1C0P325_ok,gf11R1C0P326_ok⟩⟩,gf11R1C0P327_ok⟩,gf11R1C0P328_ok⟩,gf11R1C0P329_ok⟩⟩
#print axioms gf11R1C0K22_ok
end HTTrees.SpectralCert
