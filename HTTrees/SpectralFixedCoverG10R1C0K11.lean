module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P178 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P178_ok :
    gf10R1C0P178.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((7/8),(57/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P179 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P179_ok :
    gf10R1C0P179.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : (((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((57/64),(29/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P180 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P180_ok :
    gf10R1C0P180.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((29/32),(15/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P181 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P181_ok :
    gf10R1C0P181.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((15/16),(31/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P182 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P182_ok :
    gf10R1C0P182.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((rootG10.splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((31/32),(1/1)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K11 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 gf10R1C0P178 gf10R1C0P179) gf10R1C0P180) (.split 0 gf10R1C0P181 gf10R1C0P182))
theorem gf10R1C0K11_ok : gf10R1C0K11.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((rootG10.splitHi 0).splitHi 0).splitHi 0) := ⟨⟨⟨gf10R1C0P178_ok,gf10R1C0P179_ok⟩,gf10R1C0P180_ok⟩,⟨gf10R1C0P181_ok,gf10R1C0P182_ok⟩⟩
#print axioms gf10R1C0K11_ok
end HTTrees.SpectralCert
