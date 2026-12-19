module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C11P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P0_ok :
    gf11R3C11P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P1_ok :
    gf11R3C11P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P2 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P2_ok :
    gf11R3C11P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change skipG11 (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(290883/800000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P3_ok :
    gf11R3C11P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((290883/800000),(146083/400000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P4 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P4_ok :
    gf11R3C11P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P5_ok :
    gf11R3C11P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P6 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P6_ok :
    gf11R3C11P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P7_ok :
    gf11R3C11P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P8_ok :
    gf11R3C11P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P9_ok :
    gf11R3C11P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(146083/400000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P10_ok :
    gf11R3C11P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((146083/400000),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P11_ok :
    gf11R3C11P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P12_ok :
    gf11R3C11P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P13_ok :
    gf11R3C11P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P14 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R3C11P14_ok :
    gf11R3C11P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P15_ok :
    gf11R3C11P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P16_ok :
    gf11R3C11P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P17_ok :
    gf11R3C11P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C11P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C11P18_ok :
    gf11R3C11P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (489/1000) (18/25)) (((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C11K0 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C11P0 (.split 0 (.split 1 gf11R3C11P1 (.split 0 gf11R3C11P2 gf11R3C11P3)) (.split 1 gf11R3C11P4 gf11R3C11P5))) (.split 1 gf11R3C11P6 gf11R3C11P7)) (.split 0 (.split 1 (.split 0 (.split 1 gf11R3C11P8 gf11R3C11P9) gf11R3C11P10) gf11R3C11P11) (.split 1 gf11R3C11P12 gf11R3C11P13))) (.split 1 (.split 0 (.split 1 gf11R3C11P14 gf11R3C11P15) gf11R3C11P16) (.split 0 gf11R3C11P17 gf11R3C11P18)))
theorem gf11R3C11K0_ok : gf11R3C11K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (489/1000) (18/25)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨⟨gf11R3C11P0_ok,⟨⟨gf11R3C11P1_ok,⟨gf11R3C11P2_ok,gf11R3C11P3_ok⟩⟩,⟨gf11R3C11P4_ok,gf11R3C11P5_ok⟩⟩⟩,⟨gf11R3C11P6_ok,gf11R3C11P7_ok⟩⟩,⟨⟨⟨⟨gf11R3C11P8_ok,gf11R3C11P9_ok⟩,gf11R3C11P10_ok⟩,gf11R3C11P11_ok⟩,⟨gf11R3C11P12_ok,gf11R3C11P13_ok⟩⟩⟩,⟨⟨⟨gf11R3C11P14_ok,gf11R3C11P15_ok⟩,gf11R3C11P16_ok⟩,⟨gf11R3C11P17_ok,gf11R3C11P18_ok⟩⟩⟩
#print axioms gf11R3C11K0_ok
end HTTrees.SpectralCert
