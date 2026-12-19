module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C10P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P75_ok :
    gf11R1C10P75.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P76_ok :
    gf11R1C10P76.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((181/500),(73683/200000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P77_ok :
    gf11R1C10P77.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P78_ok :
    gf11R1C10P78.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P79_ok :
    gf11R1C10P79.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P80_ok :
    gf11R1C10P80.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P81 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P81_ok :
    gf11R1C10P81.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P82 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P82_ok :
    gf11R1C10P82.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P83 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P83_ok :
    gf11R1C10P83.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C10P84 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C10P84_ok :
    gf11R1C10P84.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (12/25) (18/25)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C10K7 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 gf11R1C10P75 gf11R1C10P76) (.split 1 gf11R1C10P77 gf11R1C10P78)) (.split 0 gf11R1C10P79 gf11R1C10P80)) (.split 1 (.split 0 gf11R1C10P81 gf11R1C10P82) (.split 0 gf11R1C10P83 gf11R1C10P84)))
theorem gf11R1C10K7_ok : gf11R1C10K7.valid (fun B w=>(gf11TightChecker (dualRow 1) (12/25) (18/25)) B w=true) (((rootG11.splitLo 1).splitHi 1).splitLo 0) := ⟨⟨⟨⟨gf11R1C10P75_ok,gf11R1C10P76_ok⟩,⟨gf11R1C10P77_ok,gf11R1C10P78_ok⟩⟩,⟨gf11R1C10P79_ok,gf11R1C10P80_ok⟩⟩,⟨⟨gf11R1C10P81_ok,gf11R1C10P82_ok⟩,⟨gf11R1C10P83_ok,gf11R1C10P84_ok⟩⟩⟩
#print axioms gf11R1C10K7_ok
end HTTrees.SpectralCert
