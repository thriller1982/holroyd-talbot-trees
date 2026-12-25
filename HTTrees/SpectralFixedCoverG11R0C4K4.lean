module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P58_ok :
    gf11R0C4P58.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P59_ok :
    gf11R0C4P59.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P60_ok :
    gf11R0C4P60.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P61_ok :
    gf11R0C4P61.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P62_ok :
    gf11R0C4P62.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P63_ok :
    gf11R0C4P63.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P64_ok :
    gf11R0C4P64.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((101/32),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P65_ok :
    gf11R0C4P65.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(306279/800000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P66_ok :
    gf11R0C4P66.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((306279/800000),(153781/400000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P67_ok :
    gf11R0C4P67.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(101/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P68_ok :
    gf11R0C4P68.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((247/80),(999/320)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P69 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P69_ok :
    gf11R0C4P69.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((999/320),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P70 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P70_ok :
    gf11R0C4P70.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitLo 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(101/32)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P71 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P71_ok :
    gf11R0C4P71.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1).splitHi 0).splitHi 2) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((247/80),(101/32)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P72 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P72_ok :
    gf11R0C4P72.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitLo 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P73 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P73_ok :
    gf11R0C4P73.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitLo 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((101/32),(129/40)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P74 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P74_ok :
    gf11R0C4P74.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((1/124),(3/248))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P75 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P75_ok :
    gf11R0C4P75.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) := by
  change skipG11 (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2)=true
  have E : ((((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitLo 0).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((101/32),(129/40)),((3/248),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P76 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P76_ok :
    gf11R0C4P76.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitHi 0) := by
  change skipG11 ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitHi 0)=true
  have E : (((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1).splitHi 2).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((101/32),(129/40)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K4 : Cover (Fin 3) Bool := (.split 0 (.split 0 (.split 1 gf11R0C4P58 gf11R0C4P59) (.split 1 gf11R0C4P60 gf11R0C4P61)) (.split 0 (.split 1 (.split 0 gf11R0C4P62 gf11R0C4P63) (.split 2 gf11R0C4P64 (.split 0 gf11R0C4P65 gf11R0C4P66))) (.split 1 (.split 0 (.split 2 gf11R0C4P67 (.split 1 gf11R0C4P68 gf11R0C4P69)) (.split 2 gf11R0C4P70 gf11R0C4P71)) (.split 2 (.split 0 gf11R0C4P72 gf11R0C4P73) (.split 0 (.split 2 gf11R0C4P74 gf11R0C4P75) gf11R0C4P76)))))
theorem gf11R0C4K4_ok : gf11R0C4K4.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1) := ⟨⟨⟨gf11R0C4P58_ok,gf11R0C4P59_ok⟩,⟨gf11R0C4P60_ok,gf11R0C4P61_ok⟩⟩,⟨⟨⟨gf11R0C4P62_ok,gf11R0C4P63_ok⟩,⟨gf11R0C4P64_ok,⟨gf11R0C4P65_ok,gf11R0C4P66_ok⟩⟩⟩,⟨⟨⟨gf11R0C4P67_ok,⟨gf11R0C4P68_ok,gf11R0C4P69_ok⟩⟩,⟨gf11R0C4P70_ok,gf11R0C4P71_ok⟩⟩,⟨⟨gf11R0C4P72_ok,gf11R0C4P73_ok⟩,⟨⟨gf11R0C4P74_ok,gf11R0C4P75_ok⟩,gf11R0C4P76_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C4K4_ok
end HTTrees.SpectralCert
