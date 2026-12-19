module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P105 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P105_ok :
    gf11R1C10P105.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P106 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P106_ok :
    gf11R1C10P106.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P107 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P107_ok :
    gf11R1C10P107.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P108 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P108_ok :
    gf11R1C10P108.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P109 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P109_ok :
    gf11R1C10P109.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P110 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P110_ok :
    gf11R1C10P110.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P111 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P111_ok :
    gf11R1C10P111.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P112 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P112_ok :
    gf11R1C10P112.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P113 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P113_ok :
    gf11R1C10P113.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P114 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P114_ok :
    gf11R1C10P114.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P115 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P115_ok :
    gf11R1C10P115.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P116_ok :
    gf11R1C10P116.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P117 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P117_ok :
    gf11R1C10P117.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P118 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P118_ok :
    gf11R1C10P118.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P119 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P119_ok :
    gf11R1C10P119.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P120 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P120_ok :
    gf11R1C10P120.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P121 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P121_ok :
    gf11R1C10P121.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(37483/100000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P122 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P122_ok :
    gf11R1C10P122.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P123 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P123_ok :
    gf11R1C10P123.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P124 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P124_ok :
    gf11R1C10P124.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((rootG11.splitHi 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K9 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R1C10P105 (.split 1 gf11R1C10P106 gf11R1C10P107)) (.split 0 gf11R1C10P108 gf11R1C10P109)) (.split 1 (.split 0 (.split 1 gf11R1C10P110 gf11R1C10P111) (.split 1 (.split 0 gf11R1C10P112 (.split 1 gf11R1C10P113 gf11R1C10P114)) (.split 0 gf11R1C10P115 gf11R1C10P116))) (.split 0 gf11R1C10P117 (.split 1 gf11R1C10P118 gf11R1C10P119)))) (.split 0 (.split 1 gf11R1C10P120 gf11R1C10P121) (.split 1 (.split 0 gf11R1C10P122 gf11R1C10P123) gf11R1C10P124)))
theorem gf11R1C10K9_ok : gf11R1C10K9.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (rootG11.splitHi 1) := ⟨⟨⟨⟨gf11R1C10P105_ok,⟨gf11R1C10P106_ok,gf11R1C10P107_ok⟩⟩,⟨gf11R1C10P108_ok,gf11R1C10P109_ok⟩⟩,⟨⟨⟨gf11R1C10P110_ok,gf11R1C10P111_ok⟩,⟨⟨gf11R1C10P112_ok,⟨gf11R1C10P113_ok,gf11R1C10P114_ok⟩⟩,⟨gf11R1C10P115_ok,gf11R1C10P116_ok⟩⟩⟩,⟨gf11R1C10P117_ok,⟨gf11R1C10P118_ok,gf11R1C10P119_ok⟩⟩⟩⟩,⟨⟨gf11R1C10P120_ok,gf11R1C10P121_ok⟩,⟨⟨gf11R1C10P122_ok,gf11R1C10P123_ok⟩,gf11R1C10P124_ok⟩⟩⟩
#print axioms gf11R1C10K9_ok
end HTTrees.SpectralCert
