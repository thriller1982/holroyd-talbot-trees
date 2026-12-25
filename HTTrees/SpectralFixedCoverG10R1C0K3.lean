module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P37 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P37_ok :
    gf10R1C0P37.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(49/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P38 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P38_ok :
    gf10R1C0P38.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((49/128),(25/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P39 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P39_ok :
    gf10R1C0P39.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/8),(49/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P40 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P40_ok :
    gf10R1C0P40.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((3/8),(49/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P41 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P41_ok :
    gf10R1C0P41.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(97/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P42 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P42_ok :
    gf10R1C0P42.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((97/256),(49/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P43 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P43_ok :
    gf10R1C0P43.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((49/128),(25/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P44 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P44_ok :
    gf10R1C0P44.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((49/128),(25/64)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P45 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P45_ok :
    gf10R1C0P45.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((49/128),(99/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P46 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P46_ok :
    gf10R1C0P46.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((99/256),(25/64)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P47 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P47_ok :
    gf10R1C0P47.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 1)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 1) : Box (Fin 2)) = ![((25/64),(13/32)),((0/1),(1/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P48 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P48_ok :
    gf10R1C0P48.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 1)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 1) : Box (Fin 2)) = ![((25/64),(13/32)),((1/248),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P49 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P49_ok :
    gf10R1C0P49.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((25/64),(51/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P50 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P50_ok :
    gf10R1C0P50.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((25/64),(51/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P51 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P51_ok :
    gf10R1C0P51.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((25/64),(101/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P52 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P52_ok :
    gf10R1C0P52.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((101/256),(51/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P53 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P53_ok :
    gf10R1C0P53.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((51/128),(13/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P54 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P54_ok :
    gf10R1C0P54.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((51/128),(13/32)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P55 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P55_ok :
    gf10R1C0P55.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((51/128),(13/32)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K3 : Cover (Fin 2) Bool := (.split 0 (.split 1 (.split 0 gf10R1C0P37 gf10R1C0P38) (.split 0 (.split 1 gf10R1C0P39 (.split 1 gf10R1C0P40 (.split 0 gf10R1C0P41 gf10R1C0P42))) (.split 1 gf10R1C0P43 (.split 1 gf10R1C0P44 (.split 0 gf10R1C0P45 gf10R1C0P46))))) (.split 1 (.split 1 gf10R1C0P47 gf10R1C0P48) (.split 0 (.split 1 gf10R1C0P49 (.split 1 gf10R1C0P50 (.split 0 gf10R1C0P51 gf10R1C0P52))) (.split 1 gf10R1C0P53 (.split 1 gf10R1C0P54 gf10R1C0P55)))))
theorem gf10R1C0K3_ok : gf10R1C0K3.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R1C0P37_ok,gf10R1C0P38_ok⟩,⟨⟨gf10R1C0P39_ok,⟨gf10R1C0P40_ok,⟨gf10R1C0P41_ok,gf10R1C0P42_ok⟩⟩⟩,⟨gf10R1C0P43_ok,⟨gf10R1C0P44_ok,⟨gf10R1C0P45_ok,gf10R1C0P46_ok⟩⟩⟩⟩⟩,⟨⟨gf10R1C0P47_ok,gf10R1C0P48_ok⟩,⟨⟨gf10R1C0P49_ok,⟨gf10R1C0P50_ok,⟨gf10R1C0P51_ok,gf10R1C0P52_ok⟩⟩⟩,⟨gf10R1C0P53_ok,⟨gf10R1C0P54_ok,gf10R1C0P55_ok⟩⟩⟩⟩⟩
#print axioms gf10R1C0K3_ok
end HTTrees.SpectralCert
