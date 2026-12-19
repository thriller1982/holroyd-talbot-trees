module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P46 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P46_ok :
    gf10R3C0P46.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P47 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P47_ok :
    gf10R3C0P47.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((1/124),(9/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P48 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P48_ok :
    gf10R3C0P48.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P49 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P49_ok :
    gf10R3C0P49.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((9/992),(5/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P50 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P50_ok :
    gf10R3C0P50.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P51 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P51_ok :
    gf10R3C0P51.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((5/496),(11/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P52 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P52_ok :
    gf10R3C0P52.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P53 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P53_ok :
    gf10R3C0P53.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 1).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((11/992),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P54 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P54_ok :
    gf10R3C0P54.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P55 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P55_ok :
    gf10R3C0P55.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((3/248),(13/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P56 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P56_ok :
    gf10R3C0P56.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P57 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P57_ok :
    gf10R3C0P57.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((13/992),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P58 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P58_ok :
    gf10R3C0P58.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P59 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P59_ok :
    gf10R3C0P59.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((7/496),(15/992))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P60 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P60_ok :
    gf10R3C0P60.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(13/32)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P61 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P61_ok :
    gf10R3C0P61.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 1).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((13/32),(7/16)),((15/992),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K3 : Cover (Fin 2) Bool := (.split 1 (.split 1 (.split 1 (.split 0 gf10R3C0P46 gf10R3C0P47) (.split 0 gf10R3C0P48 gf10R3C0P49)) (.split 1 (.split 0 gf10R3C0P50 gf10R3C0P51) (.split 0 gf10R3C0P52 gf10R3C0P53))) (.split 1 (.split 1 (.split 0 gf10R3C0P54 gf10R3C0P55) (.split 0 gf10R3C0P56 gf10R3C0P57)) (.split 1 (.split 0 gf10R3C0P58 gf10R3C0P59) (.split 0 gf10R3C0P60 gf10R3C0P61))))
theorem gf10R3C0K3_ok : gf10R3C0K3.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) := ⟨⟨⟨⟨gf10R3C0P46_ok,gf10R3C0P47_ok⟩,⟨gf10R3C0P48_ok,gf10R3C0P49_ok⟩⟩,⟨⟨gf10R3C0P50_ok,gf10R3C0P51_ok⟩,⟨gf10R3C0P52_ok,gf10R3C0P53_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P54_ok,gf10R3C0P55_ok⟩,⟨gf10R3C0P56_ok,gf10R3C0P57_ok⟩⟩,⟨⟨gf10R3C0P58_ok,gf10R3C0P59_ok⟩,⟨gf10R3C0P60_ok,gf10R3C0P61_ok⟩⟩⟩⟩
#print axioms gf10R3C0K3_ok
end HTTrees.SpectralCert
