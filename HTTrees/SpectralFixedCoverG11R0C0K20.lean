module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C0P255 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P255_ok :
    gf11R0C0P255.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(618973/1600000)),((129/40),(527/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P256 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P256_ok :
    gf11R0C0P256.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((61769/160000),(1236663/3200000)),((129/40),(527/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P257 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P257_ok :
    gf11R0C0P257.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((129/40),(527/160)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P258 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P258_ok :
    gf11R0C0P258.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((129/40),(1043/320)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P259 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P259_ok :
    gf11R0C0P259.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((1236663/3200000),(618973/1600000)),((1043/320),(527/160)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P260 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P260_ok :
    gf11R0C0P260.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((129/40),(527/160)),((0/1),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P261 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P261_ok :
    gf11R0C0P261.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((129/40),(527/160)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P262 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P262_ok :
    gf11R0C0P262.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((1239229/3200000),(2479741/6400000)),((129/40),(1043/320)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P263 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P263_ok :
    gf11R0C0P263.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((2479741/6400000),(19383/50000)),((129/40),(1043/320)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P264 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P264_ok :
    gf11R0C0P264.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((1239229/3200000),(2479741/6400000)),((1043/320),(527/160)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P265 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P265_ok :
    gf11R0C0P265.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((2479741/6400000),(19383/50000)),((1043/320),(527/160)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P266 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P266_ok :
    gf11R0C0P266.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((129/40),(1043/320)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P267 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P267_ok :
    gf11R0C0P267.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((129/40),(1043/320)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P268 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C0P268_ok :
    gf11R0C0P268.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 0) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1043/320),(527/160)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P269 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P269_ok :
    gf11R0C0P269.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((618973/1600000),(1239229/3200000)),((1043/320),(527/160)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C0P270 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C0P270_ok :
    gf11R0C0P270.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1239229/3200000),(19383/50000)),((129/40),(527/160)),((1/496),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C0K20 : Cover (Fin 3) Bool := (.split 0 (.split 2 gf11R0C0P255 (.split 0 gf11R0C0P256 (.split 2 gf11R0C0P257 (.split 1 gf11R0C0P258 gf11R0C0P259)))) (.split 2 (.split 0 gf11R0C0P260 (.split 2 gf11R0C0P261 (.split 1 (.split 0 gf11R0C0P262 gf11R0C0P263) (.split 0 gf11R0C0P264 gf11R0C0P265)))) (.split 0 (.split 1 (.split 2 gf11R0C0P266 gf11R0C0P267) (.split 2 gf11R0C0P268 gf11R0C0P269)) gf11R0C0P270)))
theorem gf11R0C0K20_ok : gf11R0C0K20.valid (fun B w=>(gf11TightChecker (dualRow 0) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 0).splitLo 2).splitLo 1) := ⟨⟨gf11R0C0P255_ok,⟨gf11R0C0P256_ok,⟨gf11R0C0P257_ok,⟨gf11R0C0P258_ok,gf11R0C0P259_ok⟩⟩⟩⟩,⟨⟨gf11R0C0P260_ok,⟨gf11R0C0P261_ok,⟨⟨gf11R0C0P262_ok,gf11R0C0P263_ok⟩,⟨gf11R0C0P264_ok,gf11R0C0P265_ok⟩⟩⟩⟩,⟨⟨⟨gf11R0C0P266_ok,gf11R0C0P267_ok⟩,⟨gf11R0C0P268_ok,gf11R0C0P269_ok⟩⟩,gf11R0C0P270_ok⟩⟩⟩
#print axioms gf11R0C0K20_ok
end HTTrees.SpectralCert
