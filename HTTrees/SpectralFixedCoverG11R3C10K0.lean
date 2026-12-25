module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C10P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P0_ok :
    gf11R3C10P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P1_ok :
    gf11R3C10P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P2_ok :
    gf11R3C10P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(290883/800000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P3_ok :
    gf11R3C10P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P4_ok :
    gf11R3C10P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P5 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P5_ok :
    gf11R3C10P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P6_ok :
    gf11R3C10P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P7 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P7_ok :
    gf11R3C10P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P8_ok :
    gf11R3C10P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P9_ok :
    gf11R3C10P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P10 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C10P10_ok :
    gf11R3C10P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((107/40),(867/320)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P11_ok :
    gf11R3C10P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((181/500),(580483/1600000)),((107/40),(867/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P12_ok :
    gf11R3C10P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((580483/1600000),(290883/800000)),((107/40),(867/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P13_ok :
    gf11R3C10P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(290883/800000)),((867/320),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P14_ok :
    gf11R3C10P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P15_ok :
    gf11R3C10P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(290883/800000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P16_ok :
    gf11R3C10P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P17_ok :
    gf11R3C10P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P18_ok :
    gf11R3C10P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P19_ok :
    gf11R3C10P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P20_ok :
    gf11R3C10P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P21_ok :
    gf11R3C10P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P22_ok :
    gf11R3C10P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P23_ok :
    gf11R3C10P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C10K0 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R3C10P0 (.split 0 (.split 1 gf11R3C10P1 (.split 0 gf11R3C10P2 (.split 1 gf11R3C10P3 gf11R3C10P4))) (.split 1 gf11R3C10P5 gf11R3C10P6))) (.split 1 gf11R3C10P7 (.split 0 gf11R3C10P8 gf11R3C10P9))) (.split 0 (.split 1 (.split 0 (.split 1 (.split 0 (.split 1 (.split 0 (.split 2 gf11R3C10P10 gf11R3C10P11) gf11R3C10P12) gf11R3C10P13) gf11R3C10P14) (.split 0 gf11R3C10P15 gf11R3C10P16)) (.split 1 gf11R3C10P17 gf11R3C10P18)) (.split 0 (.split 1 gf11R3C10P19 gf11R3C10P20) gf11R3C10P21)) (.split 1 gf11R3C10P22 gf11R3C10P23)))
theorem gf11R3C10K0_ok : gf11R3C10K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitLo 0) := ⟨⟨⟨gf11R3C10P0_ok,⟨⟨gf11R3C10P1_ok,⟨gf11R3C10P2_ok,⟨gf11R3C10P3_ok,gf11R3C10P4_ok⟩⟩⟩,⟨gf11R3C10P5_ok,gf11R3C10P6_ok⟩⟩⟩,⟨gf11R3C10P7_ok,⟨gf11R3C10P8_ok,gf11R3C10P9_ok⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨gf11R3C10P10_ok,gf11R3C10P11_ok⟩,gf11R3C10P12_ok⟩,gf11R3C10P13_ok⟩,gf11R3C10P14_ok⟩,⟨gf11R3C10P15_ok,gf11R3C10P16_ok⟩⟩,⟨gf11R3C10P17_ok,gf11R3C10P18_ok⟩⟩,⟨⟨gf11R3C10P19_ok,gf11R3C10P20_ok⟩,gf11R3C10P21_ok⟩⟩,⟨gf11R3C10P22_ok,gf11R3C10P23_ok⟩⟩⟩
#print axioms gf11R3C10K0_ok
end HTTrees.SpectralCert
