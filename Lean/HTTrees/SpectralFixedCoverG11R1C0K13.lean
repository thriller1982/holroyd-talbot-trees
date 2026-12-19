module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P152 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P152_ok :
    gf11R1C0P152.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((129/40),(527/160)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P153 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P153_ok :
    gf11R1C0P153.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((129/40),(527/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P154 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P154_ok :
    gf11R1C0P154.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((129/40),(527/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P155 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P155_ok :
    gf11R1C0P155.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((129/40),(1043/320)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P156 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P156_ok :
    gf11R1C0P156.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((616407/1600000),(61769/160000)),((1043/320),(527/160)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P157 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P157_ok :
    gf11R1C0P157.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((129/40),(1043/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P158 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P158_ok :
    gf11R1C0P158.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((129/40),(1043/320)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P159 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P159_ok :
    gf11R1C0P159.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((1043/320),(527/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P160 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P160_ok :
    gf11R1C0P160.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((1043/320),(527/160)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P161 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P161_ok :
    gf11R1C0P161.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((527/160),(269/80)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P162 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P162_ok :
    gf11R1C0P162.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(616407/1600000)),((527/160),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P163 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P163_ok :
    gf11R1C0P163.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(1231531/3200000)),((527/160),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P164 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P164_ok :
    gf11R1C0P164.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((527/160),(213/64)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P165 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P165_ok :
    gf11R1C0P165.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((1231531/3200000),(616407/1600000)),((213/64),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P166 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P166_ok :
    gf11R1C0P166.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((527/160),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P167 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P167_ok :
    gf11R1C0P167.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((527/160),(213/64)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P168 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P168_ok :
    gf11R1C0P168.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((213/64),(269/80)),((1/248),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P169 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P169_ok :
    gf11R1C0P169.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((527/160),(213/64)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P170 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P170_ok :
    gf11R1C0P170.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((527/160),(213/64)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P171 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P171_ok :
    gf11R1C0P171.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((213/64),(269/80)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P172 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P172_ok :
    gf11R1C0P172.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((616407/1600000),(1234097/3200000)),((213/64),(269/80)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P173 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P173_ok :
    gf11R1C0P173.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1234097/3200000),(61769/160000)),((527/160),(269/80)),((3/496),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K13 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R1C0P152 (.split 0 (.split 2 gf11R1C0P153 gf11R1C0P154) (.split 2 (.split 1 gf11R1C0P155 gf11R1C0P156) (.split 1 (.split 0 gf11R1C0P157 gf11R1C0P158) (.split 0 gf11R1C0P159 gf11R1C0P160))))) (.split 2 gf11R1C0P161 (.split 0 (.split 2 gf11R1C0P162 (.split 0 gf11R1C0P163 (.split 1 gf11R1C0P164 gf11R1C0P165))) (.split 2 (.split 0 gf11R1C0P166 (.split 1 gf11R1C0P167 gf11R1C0P168)) (.split 0 (.split 1 (.split 2 gf11R1C0P169 gf11R1C0P170) (.split 2 gf11R1C0P171 gf11R1C0P172)) gf11R1C0P173)))))
theorem gf11R1C0K13_ok : gf11R1C0K13.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 0) := ⟨⟨gf11R1C0P152_ok,⟨⟨gf11R1C0P153_ok,gf11R1C0P154_ok⟩,⟨⟨gf11R1C0P155_ok,gf11R1C0P156_ok⟩,⟨⟨gf11R1C0P157_ok,gf11R1C0P158_ok⟩,⟨gf11R1C0P159_ok,gf11R1C0P160_ok⟩⟩⟩⟩⟩,⟨gf11R1C0P161_ok,⟨⟨gf11R1C0P162_ok,⟨gf11R1C0P163_ok,⟨gf11R1C0P164_ok,gf11R1C0P165_ok⟩⟩⟩,⟨⟨gf11R1C0P166_ok,⟨gf11R1C0P167_ok,gf11R1C0P168_ok⟩⟩,⟨⟨⟨gf11R1C0P169_ok,gf11R1C0P170_ok⟩,⟨gf11R1C0P171_ok,gf11R1C0P172_ok⟩⟩,gf11R1C0P173_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C0K13_ok
end HTTrees.SpectralCert
