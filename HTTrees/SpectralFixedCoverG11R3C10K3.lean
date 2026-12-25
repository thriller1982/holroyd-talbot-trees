module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C10P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P48_ok :
    gf11R3C10P48.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P49_ok :
    gf11R3C10P49.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P50_ok :
    gf11R3C10P50.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P51_ok :
    gf11R3C10P51.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P52_ok :
    gf11R3C10P52.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P53_ok :
    gf11R3C10P53.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P54_ok :
    gf11R3C10P54.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P55_ok :
    gf11R3C10P55.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P56_ok :
    gf11R3C10P56.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P57_ok :
    gf11R3C10P57.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P58_ok :
    gf11R3C10P58.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P59_ok :
    gf11R3C10P59.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P60_ok :
    gf11R3C10P60.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P61_ok :
    gf11R3C10P61.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P62_ok :
    gf11R3C10P62.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P63_ok :
    gf11R3C10P63.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P64_ok :
    gf11R3C10P64.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P65_ok :
    gf11R3C10P65.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P66_ok :
    gf11R3C10P66.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P67_ok :
    gf11R3C10P67.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C10P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C10P68_ok :
    gf11R3C10P68.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (12/25) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C10K3 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 1 (.split 0 gf11R3C10P48 gf11R3C10P49) (.split 0 gf11R3C10P50 gf11R3C10P51)) (.split 1 (.split 0 gf11R3C10P52 gf11R3C10P53) gf11R3C10P54)) (.split 1 (.split 0 (.split 1 gf11R3C10P55 gf11R3C10P56) (.split 1 gf11R3C10P57 gf11R3C10P58)) (.split 0 (.split 1 gf11R3C10P59 gf11R3C10P60) (.split 1 gf11R3C10P61 gf11R3C10P62)))) (.split 0 (.split 1 (.split 1 gf11R3C10P63 gf11R3C10P64) gf11R3C10P65) (.split 1 (.split 0 gf11R3C10P66 gf11R3C10P67) gf11R3C10P68)))
theorem gf11R3C10K3_ok : gf11R3C10K3.valid (fun B w=>(gf11TightChecker (dualRow 3) (12/25) (18/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨⟨gf11R3C10P48_ok,gf11R3C10P49_ok⟩,⟨gf11R3C10P50_ok,gf11R3C10P51_ok⟩⟩,⟨⟨gf11R3C10P52_ok,gf11R3C10P53_ok⟩,gf11R3C10P54_ok⟩⟩,⟨⟨⟨gf11R3C10P55_ok,gf11R3C10P56_ok⟩,⟨gf11R3C10P57_ok,gf11R3C10P58_ok⟩⟩,⟨⟨gf11R3C10P59_ok,gf11R3C10P60_ok⟩,⟨gf11R3C10P61_ok,gf11R3C10P62_ok⟩⟩⟩⟩,⟨⟨⟨gf11R3C10P63_ok,gf11R3C10P64_ok⟩,gf11R3C10P65_ok⟩,⟨⟨gf11R3C10P66_ok,gf11R3C10P67_ok⟩,gf11R3C10P68_ok⟩⟩⟩
#print axioms gf11R3C10K3_ok
end HTTrees.SpectralCert
