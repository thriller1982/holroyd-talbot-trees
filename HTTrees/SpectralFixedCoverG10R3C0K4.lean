module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P62 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P62_ok :
    gf10R3C0P62.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : ((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((7/16),(15/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P63 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P63_ok :
    gf10R3C0P63.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((15/32),(31/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P64 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P64_ok :
    gf10R3C0P64.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : (((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((31/64),(1/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K4 : Cover (Fin 2) Bool := (.split 0 gf10R3C0P62 (.split 0 gf10R3C0P63 gf10R3C0P64))
theorem gf10R3C0K4_ok : gf10R3C0K4.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitHi 0) := ⟨gf10R3C0P62_ok,⟨gf10R3C0P63_ok,gf10R3C0P64_ok⟩⟩
#print axioms gf10R3C0K4_ok
end HTTrees.SpectralCert
