module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C1P0 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P0_ok :
    gf11R3C1P0.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P1 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P1_ok :
    gf11R3C1P1.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P2 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P2_ok :
    gf11R3C1P2.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((12/5),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P3 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P3_ok :
    gf11R3C1P3.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P4 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P4_ok :
    gf11R3C1P4.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P5 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P5_ok :
    gf11R3C1P5.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((rootG11.splitLo 1).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((107/40),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P6 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P6_ok :
    gf11R3C1P6.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P7 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P7_ok :
    gf11R3C1P7.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P8 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P8_ok :
    gf11R3C1P8.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) ((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P9 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P9_ok :
    gf11R3C1P9.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P10_ok :
    gf11R3C1P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P11_ok :
    gf11R3C1P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C1P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C1P12_ok :
    gf11R3C1P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (11/25) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C1K0 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 0 gf11R3C1P0 gf11R3C1P1) gf11R3C1P2) (.split 0 (.split 0 gf11R3C1P3 gf11R3C1P4) gf11R3C1P5)) (.split 1 (.split 0 (.split 0 gf11R3C1P6 gf11R3C1P7) gf11R3C1P8) (.split 0 (.split 0 gf11R3C1P9 gf11R3C1P10) (.split 1 gf11R3C1P11 gf11R3C1P12))))
theorem gf11R3C1K0_ok : gf11R3C1K0.valid (fun B w=>(gf11TightChecker (dualRow 3) (11/25) (131/200)) B w=true) (rootG11.splitLo 1) := ⟨⟨⟨⟨gf11R3C1P0_ok,gf11R3C1P1_ok⟩,gf11R3C1P2_ok⟩,⟨⟨gf11R3C1P3_ok,gf11R3C1P4_ok⟩,gf11R3C1P5_ok⟩⟩,⟨⟨⟨gf11R3C1P6_ok,gf11R3C1P7_ok⟩,gf11R3C1P8_ok⟩,⟨⟨gf11R3C1P9_ok,gf11R3C1P10_ok⟩,⟨gf11R3C1P11_ok,gf11R3C1P12_ok⟩⟩⟩⟩
#print axioms gf11R3C1K0_ok
end HTTrees.SpectralCert
