module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P93 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P93_ok :
    gf10R1C0P93.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((9/16),(73/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P94 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P94_ok :
    gf10R1C0P94.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((9/16),(73/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P95 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P95_ok :
    gf10R1C0P95.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((73/128),(37/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P96 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P96_ok :
    gf10R1C0P96.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((73/128),(37/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P97 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P97_ok :
    gf10R1C0P97.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((37/64),(75/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P98 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P98_ok :
    gf10R1C0P98.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((37/64),(75/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P99 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P99_ok :
    gf10R1C0P99.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((75/128),(19/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P100 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P100_ok :
    gf10R1C0P100.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((75/128),(19/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P101 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P101_ok :
    gf10R1C0P101.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((19/32),(77/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P102 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P102_ok :
    gf10R1C0P102.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((19/32),(77/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P103 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P103_ok :
    gf10R1C0P103.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((19/32),(77/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P104 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P104_ok :
    gf10R1C0P104.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((77/128),(39/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P105 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P105_ok :
    gf10R1C0P105.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((77/128),(39/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P106 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P106_ok :
    gf10R1C0P106.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((39/64),(79/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P107 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P107_ok :
    gf10R1C0P107.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((39/64),(79/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P108 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P108_ok :
    gf10R1C0P108.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((79/128),(5/8)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P109 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P109_ok :
    gf10R1C0P109.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((79/128),(5/8)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K7 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R1C0P93 gf10R1C0P94) (.split 1 gf10R1C0P95 gf10R1C0P96)) (.split 0 (.split 1 gf10R1C0P97 gf10R1C0P98) (.split 1 gf10R1C0P99 gf10R1C0P100))) (.split 0 (.split 0 (.split 1 gf10R1C0P101 (.split 1 gf10R1C0P102 gf10R1C0P103)) (.split 1 gf10R1C0P104 gf10R1C0P105)) (.split 0 (.split 1 gf10R1C0P106 gf10R1C0P107) (.split 1 gf10R1C0P108 gf10R1C0P109))))
theorem gf10R1C0K7_ok : gf10R1C0K7.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitHi 0).splitLo 0).splitLo 0).splitHi 0) := ⟨⟨⟨⟨gf10R1C0P93_ok,gf10R1C0P94_ok⟩,⟨gf10R1C0P95_ok,gf10R1C0P96_ok⟩⟩,⟨⟨gf10R1C0P97_ok,gf10R1C0P98_ok⟩,⟨gf10R1C0P99_ok,gf10R1C0P100_ok⟩⟩⟩,⟨⟨⟨gf10R1C0P101_ok,⟨gf10R1C0P102_ok,gf10R1C0P103_ok⟩⟩,⟨gf10R1C0P104_ok,gf10R1C0P105_ok⟩⟩,⟨⟨gf10R1C0P106_ok,gf10R1C0P107_ok⟩,⟨gf10R1C0P108_ok,gf10R1C0P109_ok⟩⟩⟩⟩
#print axioms gf10R1C0K7_ok
end HTTrees.SpectralCert
