module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C4P0 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P0_ok :
    gf11R1C4P0.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P1 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P1_ok :
    gf11R1C4P1.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P2_ok :
    gf11R1C4P2.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P3_ok :
    gf11R1C4P3.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P4 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P4_ok :
    gf11R1C4P4.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P5_ok :
    gf11R1C4P5.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P6_ok :
    gf11R1C4P6.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P7_ok :
    gf11R1C4P7.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P8_ok :
    gf11R1C4P8.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P9_ok :
    gf11R1C4P9.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P10_ok :
    gf11R1C4P10.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P11_ok :
    gf11R1C4P11.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P12_ok :
    gf11R1C4P12.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P13_ok :
    gf11R1C4P13.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P14_ok :
    gf11R1C4P14.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P15_ok :
    gf11R1C4P15.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P16_ok :
    gf11R1C4P16.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C4K0 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R1C4P0 (.split 0 (.split 1 gf11R1C4P1 gf11R1C4P2) gf11R1C4P3)) (.split 1 (.split 0 gf11R1C4P4 gf11R1C4P5) (.split 0 gf11R1C4P6 gf11R1C4P7))) (.split 0 (.split 1 (.split 0 gf11R1C4P8 gf11R1C4P9) (.split 0 gf11R1C4P10 gf11R1C4P11)) (.split 1 (.split 0 gf11R1C4P12 gf11R1C4P13) (.split 0 gf11R1C4P14 (.split 1 gf11R1C4P15 gf11R1C4P16)))))
theorem gf11R1C4K0_ok : gf11R1C4K0.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((rootG11.splitLo 1).splitLo 1) := ⟨⟨⟨gf11R1C4P0_ok,⟨⟨gf11R1C4P1_ok,gf11R1C4P2_ok⟩,gf11R1C4P3_ok⟩⟩,⟨⟨gf11R1C4P4_ok,gf11R1C4P5_ok⟩,⟨gf11R1C4P6_ok,gf11R1C4P7_ok⟩⟩⟩,⟨⟨⟨gf11R1C4P8_ok,gf11R1C4P9_ok⟩,⟨gf11R1C4P10_ok,gf11R1C4P11_ok⟩⟩,⟨⟨gf11R1C4P12_ok,gf11R1C4P13_ok⟩,⟨gf11R1C4P14_ok,⟨gf11R1C4P15_ok,gf11R1C4P16_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C4K0_ok
end HTTrees.SpectralCert
