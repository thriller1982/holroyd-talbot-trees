module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P330 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P330_ok :
    gf11R1C0P330.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P331 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P331_ok :
    gf11R1C0P331.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(1109/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P332 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P332_ok :
    gf11R1C0P332.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1109/320),(7/2)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P333 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P333_ok :
    gf11R1C0P333.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(1109/320)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P334 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P334_ok :
    gf11R1C0P334.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((1109/320),(7/2)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P335 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P335_ok :
    gf11R1C0P335.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((549/160),(1109/320)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P336 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P336_ok :
    gf11R1C0P336.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((549/160),(1109/320)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P337 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P337_ok :
    gf11R1C0P337.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((549/160),(1109/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P338 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P338_ok :
    gf11R1C0P338.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1109/320),(7/2)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P339 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P339_ok :
    gf11R1C0P339.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1109/320),(7/2)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P340 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P340_ok :
    gf11R1C0P340.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((1109/320),(7/2)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P341 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P341_ok :
    gf11R1C0P341.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((549/160),(1109/320)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P342 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P342_ok :
    gf11R1C0P342.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((549/160),(1109/320)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P343 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P343_ok :
    gf11R1C0P343.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((549/160),(1109/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P344 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P344_ok :
    gf11R1C0P344.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1109/320),(7/2)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P345 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P345_ok :
    gf11R1C0P345.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((1109/320),(7/2)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P346 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P346_ok :
    gf11R1C0P346.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((549/160),(7/2)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P347 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P347_ok :
    gf11R1C0P347.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((549/160),(7/2)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K23 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 2 gf11R1C0P330 (.split 1 gf11R1C0P331 gf11R1C0P332)) (.split 2 (.split 1 gf11R1C0P333 gf11R1C0P334) (.split 1 (.split 0 (.split 2 gf11R1C0P335 gf11R1C0P336) gf11R1C0P337) (.split 0 (.split 2 gf11R1C0P338 gf11R1C0P339) gf11R1C0P340)))) (.split 0 (.split 2 (.split 1 (.split 0 (.split 2 gf11R1C0P341 gf11R1C0P342) gf11R1C0P343) (.split 0 gf11R1C0P344 gf11R1C0P345)) gf11R1C0P346) gf11R1C0P347))
theorem gf11R1C0K23_ok : gf11R1C0K23.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := ⟨⟨⟨gf11R1C0P330_ok,⟨gf11R1C0P331_ok,gf11R1C0P332_ok⟩⟩,⟨⟨gf11R1C0P333_ok,gf11R1C0P334_ok⟩,⟨⟨⟨gf11R1C0P335_ok,gf11R1C0P336_ok⟩,gf11R1C0P337_ok⟩,⟨⟨gf11R1C0P338_ok,gf11R1C0P339_ok⟩,gf11R1C0P340_ok⟩⟩⟩⟩,⟨⟨⟨⟨⟨gf11R1C0P341_ok,gf11R1C0P342_ok⟩,gf11R1C0P343_ok⟩,⟨gf11R1C0P344_ok,gf11R1C0P345_ok⟩⟩,gf11R1C0P346_ok⟩,gf11R1C0P347_ok⟩⟩
#print axioms gf11R1C0K23_ok
end HTTrees.SpectralCert
