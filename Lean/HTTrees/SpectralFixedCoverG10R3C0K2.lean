module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P30 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P30_ok :
    gf10R3C0P30.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P31 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P31_ok :
    gf10R3C0P31.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((0/1),(1/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P32 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P32_ok :
    gf10R3C0P32.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P33 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P33_ok :
    gf10R3C0P33.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((1/992),(1/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P34 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P34_ok :
    gf10R3C0P34.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P35 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P35_ok :
    gf10R3C0P35.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((1/496),(3/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P36 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P36_ok :
    gf10R3C0P36.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P37 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P37_ok :
    gf10R3C0P37.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((3/992),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P38 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P38_ok :
    gf10R3C0P38.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P39 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P39_ok :
    gf10R3C0P39.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((1/248),(5/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P40 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P40_ok :
    gf10R3C0P40.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P41 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P41_ok :
    gf10R3C0P41.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((5/992),(3/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P42 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P42_ok :
    gf10R3C0P42.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P43 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P43_ok :
    gf10R3C0P43.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((3/496),(7/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P44 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P44_ok :
    gf10R3C0P44.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P45 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P45_ok :
    gf10R3C0P45.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((7/992),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K2 : Cover (Fin 2) Bool := (.split 1 (.split 1 (.split 1 (.split 0 gf10R3C0P30 gf10R3C0P31) (.split 0 gf10R3C0P32 gf10R3C0P33)) (.split 1 (.split 0 gf10R3C0P34 gf10R3C0P35) (.split 0 gf10R3C0P36 gf10R3C0P37))) (.split 1 (.split 1 (.split 0 gf10R3C0P38 gf10R3C0P39) (.split 0 gf10R3C0P40 gf10R3C0P41)) (.split 1 (.split 0 gf10R3C0P42 gf10R3C0P43) (.split 0 gf10R3C0P44 gf10R3C0P45))))
theorem gf10R3C0K2_ok : gf10R3C0K2.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := ⟨⟨⟨⟨gf10R3C0P30_ok,gf10R3C0P31_ok⟩,⟨gf10R3C0P32_ok,gf10R3C0P33_ok⟩⟩,⟨⟨gf10R3C0P34_ok,gf10R3C0P35_ok⟩,⟨gf10R3C0P36_ok,gf10R3C0P37_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P38_ok,gf10R3C0P39_ok⟩,⟨gf10R3C0P40_ok,gf10R3C0P41_ok⟩⟩,⟨⟨gf10R3C0P42_ok,gf10R3C0P43_ok⟩,⟨gf10R3C0P44_ok,gf10R3C0P45_ok⟩⟩⟩⟩
#print axioms gf10R3C0K2_ok
end HTTrees.SpectralCert
