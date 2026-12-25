module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C0P219 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P219_ok :
    gf11R2C0P219.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P220 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P220_ok :
    gf11R2C0P220.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P221 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P221_ok :
    gf11R2C0P221.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P222 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P222_ok :
    gf11R2C0P222.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P223 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P223_ok :
    gf11R2C0P223.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P224 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P224_ok :
    gf11R2C0P224.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P225 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P225_ok :
    gf11R2C0P225.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P226 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P226_ok :
    gf11R2C0P226.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P227 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P227_ok :
    gf11R2C0P227.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C0P228 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C0P228_ok :
    gf11R2C0P228.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 2) (43/100) (131/200)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C0K16 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R2C0P219 gf11R2C0P220) gf11R2C0P221) (.split 1 (.split 0 (.split 1 gf11R2C0P222 gf11R2C0P223) (.split 1 (.split 0 gf11R2C0P224 gf11R2C0P225) gf11R2C0P226)) (.split 0 gf11R2C0P227 gf11R2C0P228)))
theorem gf11R2C0K16_ok : gf11R2C0K16.valid (fun B w=>(gf11TightChecker (dualRow 2) (43/100) (131/200)) B w=true) ((rootG11.splitHi 1).splitHi 1) := ⟨⟨⟨gf11R2C0P219_ok,gf11R2C0P220_ok⟩,gf11R2C0P221_ok⟩,⟨⟨⟨gf11R2C0P222_ok,gf11R2C0P223_ok⟩,⟨⟨gf11R2C0P224_ok,gf11R2C0P225_ok⟩,gf11R2C0P226_ok⟩⟩,⟨gf11R2C0P227_ok,gf11R2C0P228_ok⟩⟩⟩
#print axioms gf11R2C0K16_ok
end HTTrees.SpectralCert
