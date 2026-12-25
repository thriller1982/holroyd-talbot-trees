module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C4P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P57_ok :
    gf11R1C4P57.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((7/2),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P58_ok :
    gf11R1C4P58.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P59_ok :
    gf11R1C4P59.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P60_ok :
    gf11R1C4P60.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P61_ok :
    gf11R1C4P61.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((151/40),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P62_ok :
    gf11R1C4P62.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P63_ok :
    gf11R1C4P63.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P64_ok :
    gf11R1C4P64.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P65_ok :
    gf11R1C4P65.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P66_ok :
    gf11R1C4P66.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(571/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P67_ok :
    gf11R1C4P67.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((571/160),(291/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P68_ok :
    gf11R1C4P68.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((7/2),(571/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P69 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P69_ok :
    gf11R1C4P69.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((7/2),(571/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P70_ok :
    gf11R1C4P70.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((571/160),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P71 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C4P71_ok :
    gf11R1C4P71.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0)=true
  have E : (((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 2).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((571/160),(291/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P72_ok :
    gf11R1C4P72.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P73_ok :
    gf11R1C4P73.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(151/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P74_ok :
    gf11R1C4P74.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P75 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P75_ok :
    gf11R1C4P75.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P76 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P76_ok :
    gf11R1C4P76.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P77 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P77_ok :
    gf11R1C4P77.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P78 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P78_ok :
    gf11R1C4P78.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P79 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P79_ok :
    gf11R1C4P79.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C4P80 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C4P80_ok :
    gf11R1C4P80.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (9/20) (17/25)) ((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C4K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R1C4P57 (.split 1 gf11R1C4P58 gf11R1C4P59)) (.split 0 gf11R1C4P60 gf11R1C4P61)) (.split 1 (.split 0 (.split 1 gf11R1C4P62 gf11R1C4P63) (.split 1 (.split 0 (.split 2 gf11R1C4P64 gf11R1C4P65) (.split 2 (.split 1 gf11R1C4P66 gf11R1C4P67) (.split 1 (.split 0 gf11R1C4P68 gf11R1C4P69) (.split 0 gf11R1C4P70 gf11R1C4P71)))) (.split 0 gf11R1C4P72 (.split 2 gf11R1C4P73 (.split 1 gf11R1C4P74 gf11R1C4P75))))) (.split 0 (.split 1 gf11R1C4P76 gf11R1C4P77) (.split 1 (.split 0 gf11R1C4P78 gf11R1C4P79) gf11R1C4P80))))
theorem gf11R1C4K4_ok : gf11R1C4K4.valid (fun B w=>(gf11TightChecker (dualRow 1) (9/20) (17/25)) B w=true) ((rootG11.splitHi 1).splitLo 1) := ⟨⟨⟨gf11R1C4P57_ok,⟨gf11R1C4P58_ok,gf11R1C4P59_ok⟩⟩,⟨gf11R1C4P60_ok,gf11R1C4P61_ok⟩⟩,⟨⟨⟨gf11R1C4P62_ok,gf11R1C4P63_ok⟩,⟨⟨⟨gf11R1C4P64_ok,gf11R1C4P65_ok⟩,⟨⟨gf11R1C4P66_ok,gf11R1C4P67_ok⟩,⟨⟨gf11R1C4P68_ok,gf11R1C4P69_ok⟩,⟨gf11R1C4P70_ok,gf11R1C4P71_ok⟩⟩⟩⟩,⟨gf11R1C4P72_ok,⟨gf11R1C4P73_ok,⟨gf11R1C4P74_ok,gf11R1C4P75_ok⟩⟩⟩⟩⟩,⟨⟨gf11R1C4P76_ok,gf11R1C4P77_ok⟩,⟨⟨gf11R1C4P78_ok,gf11R1C4P79_ok⟩,gf11R1C4P80_ok⟩⟩⟩⟩
#print axioms gf11R1C4K4_ok
end HTTrees.SpectralCert
