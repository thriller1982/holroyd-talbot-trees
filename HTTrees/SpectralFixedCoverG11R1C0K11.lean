module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R1C0P122 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P122_ok :
    gf11R1C0P122.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((129/40),(527/160)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P123 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P123_ok :
    gf11R1C0P123.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((129/40),(527/160)),((1/124),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P124 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P124_ok :
    gf11R1C0P124.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((129/40),(1043/320)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P125 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P125_ok :
    gf11R1C0P125.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((613841/1600000),(245793/640000)),((1043/320),(527/160)),((5/496),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P126 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P126_ok :
    gf11R1C0P126.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1043/320),(527/160)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P127 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P127_ok :
    gf11R1C0P127.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitLo 2).splitHi 0).splitHi 2).splitHi 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((245793/640000),(153781/400000)),((1043/320),(527/160)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P128 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P128_ok :
    gf11R1C0P128.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((129/40),(1043/320)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P129 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P129_ok :
    gf11R1C0P129.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((129/40),(1043/320)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P130 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P130_ok :
    gf11R1C0P130.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((306279/800000),(1226399/3200000)),((1043/320),(527/160)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P131 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R1C0P131_ok :
    gf11R1C0P131.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 1) (43/100) (131/200)) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1043/320),(527/160)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P132 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P132_ok :
    gf11R1C0P132.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2)=true
  have E : (((((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitLo 2).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((1226399/3200000),(613841/1600000)),((1043/320),(527/160)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P133 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P133_ok :
    gf11R1C0P133.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) := by
  change skipG11 ((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2)=true
  have E : (((((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitLo 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((306279/800000),(613841/1600000)),((1043/320),(527/160)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R1C0P134 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R1C0P134_ok :
    gf11R1C0P134.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((613841/1600000),(153781/400000)),((129/40),(527/160)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R1C0K11 : Cover (Fin 3) Bool := (.split 2 (.split 0 gf11R1C0P122 (.split 2 gf11R1C0P123 (.split 1 gf11R1C0P124 (.split 0 gf11R1C0P125 (.split 2 gf11R1C0P126 gf11R1C0P127))))) (.split 0 (.split 1 (.split 2 gf11R1C0P128 gf11R1C0P129) (.split 2 (.split 0 gf11R1C0P130 (.split 2 gf11R1C0P131 gf11R1C0P132)) gf11R1C0P133)) gf11R1C0P134))
theorem gf11R1C0K11_ok : gf11R1C0K11.valid (fun B w=>(gf11TightChecker (dualRow 1) (43/100) (131/200)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 0).splitLo 1) := ⟨⟨gf11R1C0P122_ok,⟨gf11R1C0P123_ok,⟨gf11R1C0P124_ok,⟨gf11R1C0P125_ok,⟨gf11R1C0P126_ok,gf11R1C0P127_ok⟩⟩⟩⟩⟩,⟨⟨⟨gf11R1C0P128_ok,gf11R1C0P129_ok⟩,⟨⟨gf11R1C0P130_ok,⟨gf11R1C0P131_ok,gf11R1C0P132_ok⟩⟩,gf11R1C0P133_ok⟩⟩,gf11R1C0P134_ok⟩⟩
#print axioms gf11R1C0K11_ok
end HTTrees.SpectralCert
