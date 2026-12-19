module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P108 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P108_ok :
    gf11R1C0P108.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P109 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P109_ok :
    gf11R1C0P109.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P110 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P110_ok :
    gf11R1C0P110.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((129/40),(527/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P111 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P111_ok :
    gf11R1C0P111.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((129/40),(1043/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P112 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P112_ok :
    gf11R1C0P112.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitLo 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((1043/320),(527/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P113 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P113_ok :
    gf11R1C0P113.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((527/160),(269/80)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P114 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P114_ok :
    gf11R1C0P114.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(24451/64000)),((527/160),(269/80)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P115 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P115_ok :
    gf11R1C0P115.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((24451/64000),(306279/800000)),((527/160),(269/80)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P116 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P116_ok :
    gf11R1C0P116.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((527/160),(213/64)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P117 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P117_ok :
    gf11R1C0P117.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((527/160),(213/64)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P118 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P118_ok :
    gf11R1C0P118.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((527/160),(213/64)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P119 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P119_ok :
    gf11R1C0P119.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((24451/64000),(1223833/3200000)),((213/64),(269/80)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P120 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P120_ok :
    gf11R1C0P120.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((213/64),(269/80)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P121 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P121_ok :
    gf11R1C0P121.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0).splitHi 1).splitHi 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1223833/3200000),(306279/800000)),((213/64),(269/80)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K10 : Cover (Fin 3) Bool := (.split 1 (.split 2 gf11R1C0P108 (.split 0 gf11R1C0P109 (.split 2 gf11R1C0P110 (.split 1 gf11R1C0P111 gf11R1C0P112)))) (.split 2 gf11R1C0P113 (.split 0 gf11R1C0P114 (.split 2 gf11R1C0P115 (.split 1 (.split 0 gf11R1C0P116 (.split 2 gf11R1C0P117 gf11R1C0P118)) (.split 0 gf11R1C0P119 (.split 2 gf11R1C0P120 gf11R1C0P121)))))))
theorem gf11R1C0K10_ok : gf11R1C0K10.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 0) := ⟨⟨gf11R1C0P108_ok,⟨gf11R1C0P109_ok,⟨gf11R1C0P110_ok,⟨gf11R1C0P111_ok,gf11R1C0P112_ok⟩⟩⟩⟩,⟨gf11R1C0P113_ok,⟨gf11R1C0P114_ok,⟨gf11R1C0P115_ok,⟨⟨gf11R1C0P116_ok,⟨gf11R1C0P117_ok,gf11R1C0P118_ok⟩⟩,⟨gf11R1C0P119_ok,⟨gf11R1C0P120_ok,gf11R1C0P121_ok⟩⟩⟩⟩⟩⟩⟩
#print axioms gf11R1C0K10_ok
end HTTrees.SpectralCert
