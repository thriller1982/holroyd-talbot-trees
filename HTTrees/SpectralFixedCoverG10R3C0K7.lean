module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option cbv.maxSteps 800000
def gf10R3C0P91 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P91_ok :
    gf10R3C0P91.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((3/4),(97/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P92 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P92_ok :
    gf10R3C0P92.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((3/4),(97/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P93 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P93_ok :
    gf10R3C0P93.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((97/128),(49/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P94 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P94_ok :
    gf10R3C0P94.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((97/128),(49/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P95 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P95_ok :
    gf10R3C0P95.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((49/64),(99/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P96 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P96_ok :
    gf10R3C0P96.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((49/64),(99/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P97 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P97_ok :
    gf10R3C0P97.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((99/128),(25/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P98 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P98_ok :
    gf10R3C0P98.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((99/128),(25/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P99 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P99_ok :
    gf10R3C0P99.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((25/32),(101/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P100 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P100_ok :
    gf10R3C0P100.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((25/32),(101/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P101 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P101_ok :
    gf10R3C0P101.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) ((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0)=true
  have E : (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitLo 0) : Box (Fin 2)) = ![((101/128),(203/256)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P102 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P102_ok :
    gf10R3C0P102.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((203/256),(51/64)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P103 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P103_ok :
    gf10R3C0P103.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitLo 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((203/256),(51/64)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P104 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P104_ok :
    gf10R3C0P104.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((51/64),(205/256)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P105 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P105_ok :
    gf10R3C0P105.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((51/64),(205/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P106 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P106_ok :
    gf10R3C0P106.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((205/256),(103/128)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P107 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P107_ok :
    gf10R3C0P107.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((205/256),(103/128)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P108 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P108_ok :
    gf10R3C0P108.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 2)) = ![((103/128),(207/256)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P109 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P109_ok :
    gf10R3C0P109.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 2)) = ![((103/128),(207/256)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P110 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P110_ok :
    gf10R3C0P110.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 2)) = ![((207/256),(13/16)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv

def gf10R3C0P111 : Cover (Fin 2) Bool := (.checked false)
private theorem gf10R3C0P111_ok :
    gf10R3C0P111.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g10Expr (dualRow 3)) (((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0).splitHi 0).splitHi 0).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 2)) = ![((207/256),(13/16)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  first | decide +kernel | cbv
def gf10R3C0K7 : Cover (Fin 2) Bool := (.split 0 (.split 0 (.split 0 (.split 1 gf10R3C0P91 gf10R3C0P92) (.split 1 gf10R3C0P93 gf10R3C0P94)) (.split 0 (.split 1 gf10R3C0P95 gf10R3C0P96) (.split 1 gf10R3C0P97 gf10R3C0P98))) (.split 0 (.split 0 (.split 1 gf10R3C0P99 gf10R3C0P100) (.split 0 gf10R3C0P101 (.split 1 gf10R3C0P102 gf10R3C0P103))) (.split 0 (.split 0 (.split 1 gf10R3C0P104 gf10R3C0P105) (.split 1 gf10R3C0P106 gf10R3C0P107)) (.split 0 (.split 1 gf10R3C0P108 gf10R3C0P109) (.split 1 gf10R3C0P110 gf10R3C0P111)))))
theorem gf10R3C0K7_ok : gf10R3C0K7.valid (fun B w=>(gf10Checker (dualRow 3)) B w=true) ((((rootG10.splitHi 0).splitHi 0).splitLo 0).splitLo 0) := ⟨⟨⟨⟨gf10R3C0P91_ok,gf10R3C0P92_ok⟩,⟨gf10R3C0P93_ok,gf10R3C0P94_ok⟩⟩,⟨⟨gf10R3C0P95_ok,gf10R3C0P96_ok⟩,⟨gf10R3C0P97_ok,gf10R3C0P98_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P99_ok,gf10R3C0P100_ok⟩,⟨gf10R3C0P101_ok,⟨gf10R3C0P102_ok,gf10R3C0P103_ok⟩⟩⟩,⟨⟨⟨gf10R3C0P104_ok,gf10R3C0P105_ok⟩,⟨gf10R3C0P106_ok,gf10R3C0P107_ok⟩⟩,⟨⟨gf10R3C0P108_ok,gf10R3C0P109_ok⟩,⟨gf10R3C0P110_ok,gf10R3C0P111_ok⟩⟩⟩⟩⟩
#print axioms gf10R3C0K7_ok
end HTTrees.SpectralCert
