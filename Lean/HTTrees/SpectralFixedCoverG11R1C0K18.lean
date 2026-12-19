module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P234 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P234_ok :
    gf11R1C0P234.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((269/80),(549/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P235 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P235_ok :
    gf11R1C0P235.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((269/80),(549/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P236 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P236_ok :
    gf11R1C0P236.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((269/80),(549/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P237 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P237_ok :
    gf11R1C0P237.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((269/80),(1087/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P238 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P238_ok :
    gf11R1C0P238.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((1087/320),(549/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P239 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P239_ok :
    gf11R1C0P239.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((269/80),(1087/320)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P240 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P240_ok :
    gf11R1C0P240.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((269/80),(1087/320)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P241 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P241_ok :
    gf11R1C0P241.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((1087/320),(549/160)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P242 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P242_ok :
    gf11R1C0P242.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((1087/320),(549/160)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P243 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P243_ok :
    gf11R1C0P243.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((549/160),(7/2)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P244 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P244_ok :
    gf11R1C0P244.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((549/160),(7/2)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P245 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P245_ok :
    gf11R1C0P245.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((549/160),(7/2)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P246 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P246_ok :
    gf11R1C0P246.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((549/160),(1109/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P247 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P247_ok :
    gf11R1C0P247.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((549/160),(1109/320)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P248 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P248_ok :
    gf11R1C0P248.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((549/160),(1109/320)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P249 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P249_ok :
    gf11R1C0P249.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((1109/320),(7/2)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K18 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R1C0P234 (.split 0 gf11R1C0P235 (.split 2 gf11R1C0P236 (.split 0 (.split 1 gf11R1C0P237 gf11R1C0P238) (.split 1 (.split 2 gf11R1C0P239 gf11R1C0P240) (.split 2 gf11R1C0P241 gf11R1C0P242)))))) (.split 2 gf11R1C0P243 (.split 0 gf11R1C0P244 (.split 2 gf11R1C0P245 (.split 1 (.split 0 gf11R1C0P246 (.split 2 gf11R1C0P247 gf11R1C0P248)) gf11R1C0P249)))))
theorem gf11R1C0K18_ok : gf11R1C0K18.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 0) := ⟨⟨gf11R1C0P234_ok,⟨gf11R1C0P235_ok,⟨gf11R1C0P236_ok,⟨⟨gf11R1C0P237_ok,gf11R1C0P238_ok⟩,⟨⟨gf11R1C0P239_ok,gf11R1C0P240_ok⟩,⟨gf11R1C0P241_ok,gf11R1C0P242_ok⟩⟩⟩⟩⟩⟩,⟨gf11R1C0P243_ok,⟨gf11R1C0P244_ok,⟨gf11R1C0P245_ok,⟨⟨gf11R1C0P246_ok,⟨gf11R1C0P247_ok,gf11R1C0P248_ok⟩⟩,gf11R1C0P249_ok⟩⟩⟩⟩⟩
#print axioms gf11R1C0K18_ok
end HTTrees.SpectralCert
