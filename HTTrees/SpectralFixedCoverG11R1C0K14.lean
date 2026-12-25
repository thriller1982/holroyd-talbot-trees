module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P174 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P174_ok :
    gf11R1C0P174.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((129/40),(527/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P175 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P175_ok :
    gf11R1C0P175.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((129/40),(1043/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P176 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P176_ok :
    gf11R1C0P176.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1043/320),(527/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P177 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P177_ok :
    gf11R1C0P177.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((129/40),(1043/320)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P178 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P178_ok :
    gf11R1C0P178.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((1043/320),(527/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P179 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P179_ok :
    gf11R1C0P179.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((129/40),(1043/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P180 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P180_ok :
    gf11R1C0P180.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((129/40),(1043/320)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P181 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P181_ok :
    gf11R1C0P181.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1043/320),(527/160)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P182 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P182_ok :
    gf11R1C0P182.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1043/320),(527/160)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P183 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P183_ok :
    gf11R1C0P183.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((1043/320),(527/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P184 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P184_ok :
    gf11R1C0P184.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((129/40),(1043/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P185 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P185_ok :
    gf11R1C0P185.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((129/40),(1043/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P186 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P186_ok :
    gf11R1C0P186.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((129/40),(1043/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P187 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P187_ok :
    gf11R1C0P187.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1043/320),(527/160)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P188 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P188_ok :
    gf11R1C0P188.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((1043/320),(527/160)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P189 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P189_ok :
    gf11R1C0P189.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((1043/320),(527/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P190 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P190_ok :
    gf11R1C0P190.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((1043/320),(527/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P191 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P191_ok :
    gf11R1C0P191.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((618973/1600000),(19383/50000)),((129/40),(527/160)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K14 : Cover (Fin 3) Bool := (.split 2 (.split 0 (.split 2 gf11R1C0P174 (.split 1 gf11R1C0P175 gf11R1C0P176)) (.split 2 (.split 1 gf11R1C0P177 gf11R1C0P178) (.split 1 (.split 0 gf11R1C0P179 gf11R1C0P180) (.split 0 (.split 2 gf11R1C0P181 gf11R1C0P182) gf11R1C0P183)))) (.split 0 (.split 1 (.split 2 (.split 0 gf11R1C0P184 gf11R1C0P185) gf11R1C0P186) (.split 2 (.split 0 (.split 2 gf11R1C0P187 gf11R1C0P188) gf11R1C0P189) gf11R1C0P190)) gf11R1C0P191))
theorem gf11R1C0K14_ok : gf11R1C0K14.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := ⟨⟨⟨gf11R1C0P174_ok,⟨gf11R1C0P175_ok,gf11R1C0P176_ok⟩⟩,⟨⟨gf11R1C0P177_ok,gf11R1C0P178_ok⟩,⟨⟨gf11R1C0P179_ok,gf11R1C0P180_ok⟩,⟨⟨gf11R1C0P181_ok,gf11R1C0P182_ok⟩,gf11R1C0P183_ok⟩⟩⟩⟩,⟨⟨⟨⟨gf11R1C0P184_ok,gf11R1C0P185_ok⟩,gf11R1C0P186_ok⟩,⟨⟨⟨gf11R1C0P187_ok,gf11R1C0P188_ok⟩,gf11R1C0P189_ok⟩,gf11R1C0P190_ok⟩⟩,gf11R1C0P191_ok⟩⟩
#print axioms gf11R1C0K14_ok
end HTTrees.SpectralCert
