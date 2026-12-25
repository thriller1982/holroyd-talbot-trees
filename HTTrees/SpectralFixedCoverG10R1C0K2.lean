module

public import HTTrees.SpectralFixedCoverReplay
public import HTTrees.SpectralFixedCenteredInt

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R1C0P15 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P15_ok :
    gf10R1C0P15.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((5/16),(21/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P16 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P16_ok :
    gf10R1C0P16.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((5/16),(41/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P17 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P17_ok :
    gf10R1C0P17.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((41/128),(21/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P18 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P18_ok :
    gf10R1C0P18.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((21/64),(11/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P19 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P19_ok :
    gf10R1C0P19.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((21/64),(43/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P20 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P20_ok :
    gf10R1C0P20.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((43/128),(11/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P21 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P21_ok :
    gf10R1C0P21.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((11/32),(23/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P22 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P22_ok :
    gf10R1C0P22.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((11/32),(45/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P23 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P23_ok :
    gf10R1C0P23.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((11/32),(45/128)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P24 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P24_ok :
    gf10R1C0P24.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((45/128),(23/64)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P25 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P25_ok :
    gf10R1C0P25.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((45/128),(23/64)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P26 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P26_ok :
    gf10R1C0P26.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 2)) = ![((45/128),(23/64)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P27 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P27_ok :
    gf10R1C0P27.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 2)) = ![((23/64),(47/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P28 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P28_ok :
    gf10R1C0P28.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 2)) = ![((47/128),(3/8)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P29 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P29_ok :
    gf10R1C0P29.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((23/64),(47/128)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P30 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P30_ok :
    gf10R1C0P30.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((23/64),(47/128)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P31 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P31_ok :
    gf10R1C0P31.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((23/64),(93/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P32 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P32_ok :
    gf10R1C0P32.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((93/256),(47/128)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P33 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P33_ok :
    gf10R1C0P33.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((47/128),(3/8)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P34 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P34_ok :
    gf10R1C0P34.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) ((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 2)) = ![((47/128),(3/8)),((3/248),(7/496))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P35 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P35_ok :
    gf10R1C0P35.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 2)) = ![((47/128),(95/256)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv

def gf10R1C0P36 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R1C0P36_ok :
    gf10R1C0P36.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 1)) (((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((((((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 2)) = ![((95/256),(3/8)),((7/496),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  rw [← certifiedFixedInt_eq]
  first | decide +kernel | cbv
def gf10R1C0K2 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 1 gf10R1C0P15 (.split 0 gf10R1C0P16 gf10R1C0P17)) (.split 1 gf10R1C0P18 (.split 0 gf10R1C0P19 gf10R1C0P20))) (.split 0 (.split 1 gf10R1C0P21 (.split 0 (.split 1 gf10R1C0P22 gf10R1C0P23) (.split 1 gf10R1C0P24 (.split 1 gf10R1C0P25 gf10R1C0P26)))) (.split 1 (.split 0 gf10R1C0P27 gf10R1C0P28) (.split 0 (.split 1 gf10R1C0P29 (.split 1 gf10R1C0P30 (.split 0 gf10R1C0P31 gf10R1C0P32))) (.split 1 gf10R1C0P33 (.split 1 gf10R1C0P34 (.split 0 gf10R1C0P35 gf10R1C0P36)))))))
theorem gf10R1C0K2_ok : gf10R1C0K2.valid (fun B w=>(gf10Checker (dualRow 1)) B w=true) ((((rootG10.splitLo 0).splitHi 0).splitLo 0).splitHi 0) := ⟨⟨⟨gf10R1C0P15_ok,⟨gf10R1C0P16_ok,gf10R1C0P17_ok⟩⟩,⟨gf10R1C0P18_ok,⟨gf10R1C0P19_ok,gf10R1C0P20_ok⟩⟩⟩,⟨⟨gf10R1C0P21_ok,⟨⟨gf10R1C0P22_ok,gf10R1C0P23_ok⟩,⟨gf10R1C0P24_ok,⟨gf10R1C0P25_ok,gf10R1C0P26_ok⟩⟩⟩⟩,⟨⟨gf10R1C0P27_ok,gf10R1C0P28_ok⟩,⟨⟨gf10R1C0P29_ok,⟨gf10R1C0P30_ok,⟨gf10R1C0P31_ok,gf10R1C0P32_ok⟩⟩⟩,⟨gf10R1C0P33_ok,⟨gf10R1C0P34_ok,⟨gf10R1C0P35_ok,gf10R1C0P36_ok⟩⟩⟩⟩⟩⟩⟩
#print axioms gf10R1C0K2_ok
end HTTrees.SpectralCert
