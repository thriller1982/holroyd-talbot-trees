module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P112 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P112_ok :
    gf10R3C0P112.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((13/16),(209/256)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P113 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P113_ok :
    gf10R3C0P113.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((13/16),(209/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P114 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P114_ok :
    gf10R3C0P114.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((209/256),(105/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P115 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P115_ok :
    gf10R3C0P115.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((209/256),(105/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P116 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P116_ok :
    gf10R3C0P116.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((105/128),(211/256)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P117 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P117_ok :
    gf10R3C0P117.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((105/128),(211/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P118 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P118_ok :
    gf10R3C0P118.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((211/256),(53/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P119 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P119_ok :
    gf10R3C0P119.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((211/256),(53/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P120 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P120_ok :
    gf10R3C0P120.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((53/64),(213/256)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P121 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P121_ok :
    gf10R3C0P121.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((53/64),(213/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P122 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P122_ok :
    gf10R3C0P122.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((213/256),(107/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P123 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P123_ok :
    gf10R3C0P123.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((213/256),(107/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P124 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P124_ok :
    gf10R3C0P124.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((107/128),(215/256)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P125 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P125_ok :
    gf10R3C0P125.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((215/256),(27/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P126 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P126_ok :
    gf10R3C0P126.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((27/32),(217/256)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P127 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P127_ok :
    gf10R3C0P127.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((217/256),(109/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P128 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P128_ok :
    gf10R3C0P128.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((109/128),(219/256)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P129 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P129_ok :
    gf10R3C0P129.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((219/256),(55/64)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P130 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P130_ok :
    gf10R3C0P130.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) : Box (Fin 2)) = ![((55/64),(221/256)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P131 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P131_ok :
    gf10R3C0P131.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0) : Box (Fin 2)) = ![((221/256),(111/128)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P132 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P132_ok :
    gf10R3C0P132.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0)=true
  have E : ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0) : Box (Fin 2)) = ![((111/128),(7/8)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K8 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 0 (.split 1 gf10R3C0P112 gf10R3C0P113) (.split 1 gf10R3C0P114 gf10R3C0P115)) (.split 0 (.split 1 gf10R3C0P116 gf10R3C0P117) (.split 1 gf10R3C0P118 gf10R3C0P119))) (.split 0 (.split 0 (.split 1 gf10R3C0P120 gf10R3C0P121) (.split 1 gf10R3C0P122 gf10R3C0P123)) (.split 0 gf10R3C0P124 gf10R3C0P125))) (.split 0 (.split 0 (.split 0 gf10R3C0P126 gf10R3C0P127) (.split 0 gf10R3C0P128 gf10R3C0P129)) (.split 0 (.split 0 gf10R3C0P130 gf10R3C0P131) gf10R3C0P132)))
theorem gf10R3C0K8_ok : gf10R3C0K8.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitHi 0) := ⟨⟨⟨⟨⟨gf10R3C0P112_ok,gf10R3C0P113_ok⟩,⟨gf10R3C0P114_ok,gf10R3C0P115_ok⟩⟩,⟨⟨gf10R3C0P116_ok,gf10R3C0P117_ok⟩,⟨gf10R3C0P118_ok,gf10R3C0P119_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P120_ok,gf10R3C0P121_ok⟩,⟨gf10R3C0P122_ok,gf10R3C0P123_ok⟩⟩,⟨gf10R3C0P124_ok,gf10R3C0P125_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P126_ok,gf10R3C0P127_ok⟩,⟨gf10R3C0P128_ok,gf10R3C0P129_ok⟩⟩,⟨⟨gf10R3C0P130_ok,gf10R3C0P131_ok⟩,gf10R3C0P132_ok⟩⟩⟩
#print axioms gf10R3C0K8_ok
end HTTrees.SpectralCert
