module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C0P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P76_ok :
    gf11R3C0P76.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P77_ok :
    gf11R3C0P77.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P78_ok :
    gf11R3C0P78.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P79_ok :
    gf11R3C0P79.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(357/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P80_ok :
    gf11R3C0P80.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((357/80),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P81_ok :
    gf11R3C0P81.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P82_ok :
    gf11R3C0P82.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P83_ok :
    gf11R3C0P83.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P84_ok :
    gf11R3C0P84.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((81/20),(67/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P85 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P85_ok :
    gf11R3C0P85.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((81/20),(67/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P86 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P86_ok :
    gf11R3C0P86.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P87 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P87_ok :
    gf11R3C0P87.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P88 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P88_ok :
    gf11R3C0P88.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(357/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P89 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P89_ok :
    gf11R3C0P89.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((357/80),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C0K5 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R3C0P76 (.split 1 gf11R3C0P77 gf11R3C0P78)) (.split 1 gf11R3C0P79 gf11R3C0P80)) (.split 1 (.split 0 (.split 1 gf11R3C0P81 gf11R3C0P82) (.split 1 (.split 2 gf11R3C0P83 (.split 0 gf11R3C0P84 gf11R3C0P85)) gf11R3C0P86)) (.split 0 gf11R3C0P87 (.split 1 gf11R3C0P88 gf11R3C0P89))))
theorem gf11R3C0K5_ok : gf11R3C0K5.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((rootG11.splitHi 1).splitHi 1) := ⟨⟨⟨gf11R3C0P76_ok,⟨gf11R3C0P77_ok,gf11R3C0P78_ok⟩⟩,⟨gf11R3C0P79_ok,gf11R3C0P80_ok⟩⟩,⟨⟨⟨gf11R3C0P81_ok,gf11R3C0P82_ok⟩,⟨⟨gf11R3C0P83_ok,⟨gf11R3C0P84_ok,gf11R3C0P85_ok⟩⟩,gf11R3C0P86_ok⟩⟩,⟨gf11R3C0P87_ok,⟨gf11R3C0P88_ok,gf11R3C0P89_ok⟩⟩⟩⟩
#print axioms gf11R3C0K5_ok
end HTTrees.SpectralCert
