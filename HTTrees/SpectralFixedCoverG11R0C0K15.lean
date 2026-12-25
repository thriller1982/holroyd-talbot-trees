module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P177 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P177_ok :
    gf11R0C0P177.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P178 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P178_ok :
    gf11R0C0P178.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P179 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P179_ok :
    gf11R0C0P179.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((129/40),(527/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P180 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P180_ok :
    gf11R0C0P180.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((129/40),(1043/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P181 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P181_ok :
    gf11R0C0P181.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((1043/320),(527/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P182 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P182_ok :
    gf11R0C0P182.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((129/40),(1043/320)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P183 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P183_ok :
    gf11R0C0P183.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((129/40),(1043/320)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P184 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P184_ok :
    gf11R0C0P184.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((1043/320),(527/160)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P185 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P185_ok :
    gf11R0C0P185.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((1043/320),(527/160)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P186 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P186_ok :
    gf11R0C0P186.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P187 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P187_ok :
    gf11R0C0P187.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P188 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P188_ok :
    gf11R0C0P188.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((527/160),(269/80)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P189 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P189_ok :
    gf11R0C0P189.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((527/160),(213/64)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P190 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P190_ok :
    gf11R0C0P190.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((213/64),(269/80)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P191 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P191_ok :
    gf11R0C0P191.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((527/160),(213/64)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P192 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P192_ok :
    gf11R0C0P192.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((527/160),(213/64)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P193 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P193_ok :
    gf11R0C0P193.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((213/64),(269/80)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P194 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P194_ok :
    gf11R0C0P194.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((213/64),(269/80)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K15 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R0C0P177 (.split 0 gf11R0C0P178 (.split 2 gf11R0C0P179 (.split 0 (.split 1 gf11R0C0P180 gf11R0C0P181) (.split 1 (.split 2 gf11R0C0P182 gf11R0C0P183) (.split 2 gf11R0C0P184 gf11R0C0P185)))))) (.split 2 gf11R0C0P186 (.split 0 gf11R0C0P187 (.split 2 gf11R0C0P188 (.split 0 (.split 1 gf11R0C0P189 gf11R0C0P190) (.split 1 (.split 2 gf11R0C0P191 gf11R0C0P192) (.split 2 gf11R0C0P193 gf11R0C0P194)))))))
theorem gf11R0C0K15_ok : gf11R0C0K15.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0) := ⟨⟨gf11R0C0P177_ok,⟨gf11R0C0P178_ok,⟨gf11R0C0P179_ok,⟨⟨gf11R0C0P180_ok,gf11R0C0P181_ok⟩,⟨⟨gf11R0C0P182_ok,gf11R0C0P183_ok⟩,⟨gf11R0C0P184_ok,gf11R0C0P185_ok⟩⟩⟩⟩⟩⟩,⟨gf11R0C0P186_ok,⟨gf11R0C0P187_ok,⟨gf11R0C0P188_ok,⟨⟨gf11R0C0P189_ok,gf11R0C0P190_ok⟩,⟨⟨gf11R0C0P191_ok,gf11R0C0P192_ok⟩,⟨gf11R0C0P193_ok,gf11R0C0P194_ok⟩⟩⟩⟩⟩⟩⟩
#print axioms gf11R0C0K15_ok
end HTTrees.SpectralCert
