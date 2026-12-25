module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P139 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P139_ok :
    gf11R0C0P139.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((101/32),(129/40)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P140 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P140_ok :
    gf11R0C0P140.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((101/32),(1021/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P141 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P141_ok :
    gf11R0C0P141.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1021/320),(129/40)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P142 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P142_ok :
    gf11R0C0P142.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((101/32),(1021/320)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P143 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P143_ok :
    gf11R0C0P143.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((1021/320),(129/40)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P144 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P144_ok :
    gf11R0C0P144.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((101/32),(1021/320)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P145 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P145_ok :
    gf11R0C0P145.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((101/32),(1021/320)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P146 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P146_ok :
    gf11R0C0P146.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((101/32),(1021/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P147 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P147_ok :
    gf11R0C0P147.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1021/320),(129/40)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P148 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P148_ok :
    gf11R0C0P148.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1021/320),(129/40)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P149 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P149_ok :
    gf11R0C0P149.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((1021/320),(129/40)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P150 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P150_ok :
    gf11R0C0P150.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((101/32),(1021/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P151 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P151_ok :
    gf11R0C0P151.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((101/32),(1021/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P152 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P152_ok :
    gf11R0C0P152.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1021/320),(129/40)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P153 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P153_ok :
    gf11R0C0P153.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1021/320),(129/40)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P154 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P154_ok :
    gf11R0C0P154.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitLo 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((1021/320),(129/40)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P155 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P155_ok :
    gf11R0C0P155.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((101/32),(129/40)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P156 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P156_ok :
    gf11R0C0P156.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((101/32),(129/40)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K11 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 2 gf11R0C0P139 (.split 1 gf11R0C0P140 gf11R0C0P141)) (.split 2 (.split 1 gf11R0C0P142 gf11R0C0P143) (.split 1 (.split 0 (.split 2 gf11R0C0P144 gf11R0C0P145) gf11R0C0P146) (.split 0 (.split 2 gf11R0C0P147 gf11R0C0P148) gf11R0C0P149)))) (.split 0 (.split 2 (.split 1 (.split 0 gf11R0C0P150 gf11R0C0P151) (.split 0 (.split 2 gf11R0C0P152 gf11R0C0P153) gf11R0C0P154)) gf11R0C0P155) gf11R0C0P156))
theorem gf11R0C0K11_ok : gf11R0C0K11.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := ⟨⟨⟨gf11R0C0P139_ok,⟨gf11R0C0P140_ok,gf11R0C0P141_ok⟩⟩,⟨⟨gf11R0C0P142_ok,gf11R0C0P143_ok⟩,⟨⟨⟨gf11R0C0P144_ok,gf11R0C0P145_ok⟩,gf11R0C0P146_ok⟩,⟨⟨gf11R0C0P147_ok,gf11R0C0P148_ok⟩,gf11R0C0P149_ok⟩⟩⟩⟩,⟨⟨⟨⟨gf11R0C0P150_ok,gf11R0C0P151_ok⟩,⟨⟨gf11R0C0P152_ok,gf11R0C0P153_ok⟩,gf11R0C0P154_ok⟩⟩,gf11R0C0P155_ok⟩,gf11R0C0P156_ok⟩⟩
#print axioms gf11R0C0K11_ok
end HTTrees.SpectralCert
