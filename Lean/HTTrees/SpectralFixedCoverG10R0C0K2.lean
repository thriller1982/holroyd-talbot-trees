module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R0C0P27 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P27_ok :
    gf10R0C0P27.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(49/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P28 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P28_ok :
    gf10R0C0P28.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((49/128),(25/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P29 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P29_ok :
    gf10R0C0P29.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/8),(49/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P30 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P30_ok :
    gf10R0C0P30.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((3/8),(49/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P31 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P31_ok :
    gf10R0C0P31.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((3/8),(97/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P32 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P32_ok :
    gf10R0C0P32.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((97/256),(49/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P33 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P33_ok :
    gf10R0C0P33.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((49/128),(25/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P34 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P34_ok :
    gf10R0C0P34.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((49/128),(25/64)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P35 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P35_ok :
    gf10R0C0P35.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((49/128),(99/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P36 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P36_ok :
    gf10R0C0P36.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((99/256),(25/64)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P37 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P37_ok :
    gf10R0C0P37.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((25/64),(51/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P38 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P38_ok :
    gf10R0C0P38.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((51/128),(13/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P39 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P39_ok :
    gf10R0C0P39.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((25/64),(51/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P40 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P40_ok :
    gf10R0C0P40.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((25/64),(51/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P41 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P41_ok :
    gf10R0C0P41.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((25/64),(101/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P42 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P42_ok :
    gf10R0C0P42.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((101/256),(51/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P43 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P43_ok :
    gf10R0C0P43.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((51/128),(13/32)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P44 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P44_ok :
    gf10R0C0P44.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) ((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((51/128),(13/32)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P45 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P45_ok :
    gf10R0C0P45.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((51/128),(103/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R0C0P46 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R0C0P46_ok :
    gf10R0C0P46.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 0)) (((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((103/256),(13/32)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R0C0K2 : Cover (Fin 2) Bool := (.split 0 (.split 1 (.split 0 gf10R0C0P27 gf10R0C0P28) (.split 0 (.split 1 gf10R0C0P29 (.split 1 gf10R0C0P30 (.split 0 gf10R0C0P31 gf10R0C0P32))) (.split 1 gf10R0C0P33 (.split 1 gf10R0C0P34 (.split 0 gf10R0C0P35 gf10R0C0P36))))) (.split 1 (.split 0 gf10R0C0P37 gf10R0C0P38) (.split 0 (.split 1 gf10R0C0P39 (.split 1 gf10R0C0P40 (.split 0 gf10R0C0P41 gf10R0C0P42))) (.split 1 gf10R0C0P43 (.split 1 gf10R0C0P44 (.split 0 gf10R0C0P45 gf10R0C0P46))))))
theorem gf10R0C0K2_ok : gf10R0C0K2.valid (fun B w=>(gf10Checker (dualRow 0)) B w=true) (((((rootG10.splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0) := ⟨⟨⟨gf10R0C0P27_ok,gf10R0C0P28_ok⟩,⟨⟨gf10R0C0P29_ok,⟨gf10R0C0P30_ok,⟨gf10R0C0P31_ok,gf10R0C0P32_ok⟩⟩⟩,⟨gf10R0C0P33_ok,⟨gf10R0C0P34_ok,⟨gf10R0C0P35_ok,gf10R0C0P36_ok⟩⟩⟩⟩⟩,⟨⟨gf10R0C0P37_ok,gf10R0C0P38_ok⟩,⟨⟨gf10R0C0P39_ok,⟨gf10R0C0P40_ok,⟨gf10R0C0P41_ok,gf10R0C0P42_ok⟩⟩⟩,⟨gf10R0C0P43_ok,⟨gf10R0C0P44_ok,⟨gf10R0C0P45_ok,gf10R0C0P46_ok⟩⟩⟩⟩⟩⟩
#print axioms gf10R0C0K2_ok
end HTTrees.SpectralCert
