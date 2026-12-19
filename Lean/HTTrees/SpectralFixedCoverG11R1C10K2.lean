module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P33 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P33_ok :
    gf11R1C10P33.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((181/500),(290883/800000)),((107/40),(1723/640)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P34 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P34_ok :
    gf11R1C10P34.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((107/40),(687/256)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P35 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P35_ok :
    gf11R1C10P35.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((181/500),(1159683/3200000)),((107/40),(687/256)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P36_ok :
    gf11R1C10P36.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((1159683/3200000),(580483/1600000)),((107/40),(687/256)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P37 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P37_ok :
    gf11R1C10P37.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((687/256),(1723/640)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P38_ok :
    gf11R1C10P38.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((687/256),(1723/640)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P39 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P39_ok :
    gf11R1C10P39.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change skipG11 (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(687/256)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P40_ok :
    gf11R1C10P40.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(687/256)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P41_ok :
    gf11R1C10P41.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((687/256),(1723/640)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P42 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P42_ok :
    gf11R1C10P42.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((1723/640),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P43_ok :
    gf11R1C10P43.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((1723/640),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P44 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P44_ok :
    gf11R1C10P44.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2) := by
  change skipG11 (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((1723/640),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P45_ok :
    gf11R1C10P45.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((1723/640),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P46 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P46_ok :
    gf11R1C10P46.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((107/40),(1723/640)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P47_ok :
    gf11R1C10P47.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((107/40),(1723/640)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P48_ok :
    gf11R1C10P48.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((1723/640),(867/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P49_ok :
    gf11R1C10P49.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((867/320),(349/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P50_ok :
    gf11R1C10P50.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((867/320),(349/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P51_ok :
    gf11R1C10P51.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(290883/800000)),((349/128),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P52_ok :
    gf11R1C10P52.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((867/320),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P53_ok :
    gf11R1C10P53.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((146083/400000),(293449/800000)),((107/40),(867/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P54_ok :
    gf11R1C10P54.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((293449/800000),(73683/200000)),((107/40),(867/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P55_ok :
    gf11R1C10P55.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((867/320),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K2 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 (.split 2 gf11R1C10P33 (.split 0 (.split 1 (.split 2 gf11R1C10P34 (.split 0 gf11R1C10P35 gf11R1C10P36)) (.split 2 gf11R1C10P37 gf11R1C10P38)) (.split 1 (.split 2 gf11R1C10P39 gf11R1C10P40) gf11R1C10P41))) (.split 0 (.split 2 gf11R1C10P42 gf11R1C10P43) (.split 2 gf11R1C10P44 gf11R1C10P45))) (.split 1 (.split 2 gf11R1C10P46 gf11R1C10P47) gf11R1C10P48)) (.split 0 (.split 1 (.split 0 gf11R1C10P49 gf11R1C10P50) gf11R1C10P51) gf11R1C10P52)) (.split 1 (.split 0 gf11R1C10P53 gf11R1C10P54) gf11R1C10P55))
theorem gf11R1C10K2_ok : gf11R1C10K2.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := ⟨⟨⟨⟨⟨gf11R1C10P33_ok,⟨⟨⟨gf11R1C10P34_ok,⟨gf11R1C10P35_ok,gf11R1C10P36_ok⟩⟩,⟨gf11R1C10P37_ok,gf11R1C10P38_ok⟩⟩,⟨⟨gf11R1C10P39_ok,gf11R1C10P40_ok⟩,gf11R1C10P41_ok⟩⟩⟩,⟨⟨gf11R1C10P42_ok,gf11R1C10P43_ok⟩,⟨gf11R1C10P44_ok,gf11R1C10P45_ok⟩⟩⟩,⟨⟨gf11R1C10P46_ok,gf11R1C10P47_ok⟩,gf11R1C10P48_ok⟩⟩,⟨⟨⟨gf11R1C10P49_ok,gf11R1C10P50_ok⟩,gf11R1C10P51_ok⟩,gf11R1C10P52_ok⟩⟩,⟨⟨gf11R1C10P53_ok,gf11R1C10P54_ok⟩,gf11R1C10P55_ok⟩⟩
#print axioms gf11R1C10K2_ok
end HTTrees.SpectralCert
