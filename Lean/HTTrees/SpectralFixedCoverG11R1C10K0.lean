module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P0_ok :
    gf11R1C10P0.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P1_ok :
    gf11R1C10P1.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P2_ok :
    gf11R1C10P2.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P3 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P3_ok :
    gf11R1C10P3.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(290883/800000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P4 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P4_ok :
    gf11R1C10P4.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((169/64),(1701/640)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P5 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P5_ok :
    gf11R1C10P5.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((1701/640),(107/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P6 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P6_ok :
    gf11R1C10P6.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((1701/640),(107/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P7_ok :
    gf11R1C10P7.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((290883/800000),(583049/1600000)),((1701/640),(107/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P8_ok :
    gf11R1C10P8.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((583049/1600000),(146083/400000)),((1701/640),(107/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P9 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P9_ok :
    gf11R1C10P9.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P10 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P10_ok :
    gf11R1C10P10.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((146083/400000),(293449/800000)),((169/64),(1701/640)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P11_ok :
    gf11R1C10P11.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((146083/400000),(293449/800000)),((169/64),(1701/640)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P12 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P12_ok :
    gf11R1C10P12.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((146083/400000),(293449/800000)),((1701/640),(107/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P13_ok :
    gf11R1C10P13.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((146083/400000),(293449/800000)),((1701/640),(107/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P14_ok :
    gf11R1C10P14.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((293449/800000),(73683/200000)),((169/64),(1701/640)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P15_ok :
    gf11R1C10P15.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((293449/800000),(73683/200000)),((1701/640),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P16 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P16_ok :
    gf11R1C10P16.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P17 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P17_ok :
    gf11R1C10P17.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((203/80),(823/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P18_ok :
    gf11R1C10P18.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((823/320),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P19 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C10P19_ok :
    gf11R1C10P19.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((73683/200000),(59203/160000)),((417/160),(169/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P20_ok :
    gf11R1C10P20.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((73683/200000),(59203/160000)),((417/160),(169/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P21_ok :
    gf11R1C10P21.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((59203/160000),(148649/400000)),((417/160),(169/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P22_ok :
    gf11R1C10P22.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(148649/400000)),((169/64),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P23_ok :
    gf11R1C10P23.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((148649/400000),(37483/100000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K0 : Cover (Fin 3) Bool := (.split 1 gf11R1C10P0 (.split 0 (.split 1 gf11R1C10P1 (.split 0 (.split 1 gf11R1C10P2 (.split 0 gf11R1C10P3 (.split 1 gf11R1C10P4 (.split 2 gf11R1C10P5 (.split 0 (.split 2 gf11R1C10P6 gf11R1C10P7) gf11R1C10P8))))) (.split 1 gf11R1C10P9 (.split 0 (.split 1 (.split 2 gf11R1C10P10 gf11R1C10P11) (.split 2 gf11R1C10P12 gf11R1C10P13)) (.split 1 gf11R1C10P14 gf11R1C10P15))))) (.split 1 (.split 0 gf11R1C10P16 (.split 1 gf11R1C10P17 gf11R1C10P18)) (.split 0 (.split 1 (.split 0 (.split 2 gf11R1C10P19 gf11R1C10P20) gf11R1C10P21) gf11R1C10P22) gf11R1C10P23))))
theorem gf11R1C10K0_ok : gf11R1C10K0.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0) := ⟨gf11R1C10P0_ok,⟨⟨gf11R1C10P1_ok,⟨⟨gf11R1C10P2_ok,⟨gf11R1C10P3_ok,⟨gf11R1C10P4_ok,⟨gf11R1C10P5_ok,⟨⟨gf11R1C10P6_ok,gf11R1C10P7_ok⟩,gf11R1C10P8_ok⟩⟩⟩⟩⟩,⟨gf11R1C10P9_ok,⟨⟨⟨gf11R1C10P10_ok,gf11R1C10P11_ok⟩,⟨gf11R1C10P12_ok,gf11R1C10P13_ok⟩⟩,⟨gf11R1C10P14_ok,gf11R1C10P15_ok⟩⟩⟩⟩⟩,⟨⟨gf11R1C10P16_ok,⟨gf11R1C10P17_ok,gf11R1C10P18_ok⟩⟩,⟨⟨⟨⟨gf11R1C10P19_ok,gf11R1C10P20_ok⟩,gf11R1C10P21_ok⟩,gf11R1C10P22_ok⟩,gf11R1C10P23_ok⟩⟩⟩⟩
#print axioms gf11R1C10K0_ok
end HTTrees.SpectralCert
