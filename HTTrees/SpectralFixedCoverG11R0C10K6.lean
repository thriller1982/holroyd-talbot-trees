module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C10P90 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P90_ok :
    gf11R0C10P90.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P91 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P91_ok :
    gf11R0C10P91.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P92 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P92_ok :
    gf11R0C10P92.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P93 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P93_ok :
    gf11R0C10P93.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P94 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P94_ok :
    gf11R0C10P94.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P95 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P95_ok :
    gf11R0C10P95.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P96 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P96_ok :
    gf11R0C10P96.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P97 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P97_ok :
    gf11R0C10P97.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P98 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P98_ok :
    gf11R0C10P98.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P99 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P99_ok :
    gf11R0C10P99.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P100 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P100_ok :
    gf11R0C10P100.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P101 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P101_ok :
    gf11R0C10P101.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P102 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P102_ok :
    gf11R0C10P102.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P103 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P103_ok :
    gf11R0C10P103.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((45/16),(911/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P104 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P104_ok :
    gf11R0C10P104.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((911/320),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P105 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P105_ok :
    gf11R0C10P105.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P106 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P106_ok :
    gf11R0C10P106.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P107 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P107_ok :
    gf11R0C10P107.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((461/160),(933/320)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C10P108 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C10P108_ok :
    gf11R0C10P108.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (12/25) (18/25)) ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((933/320),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C10K6 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 (.split 1 gf11R0C10P90 gf11R0C10P91) (.split 1 gf11R0C10P92 gf11R0C10P93)) (.split 1 (.split 0 gf11R0C10P94 gf11R0C10P95) (.split 0 gf11R0C10P96 gf11R0C10P97))) (.split 1 (.split 1 (.split 0 gf11R0C10P98 gf11R0C10P99) (.split 0 gf11R0C10P100 gf11R0C10P101)) (.split 1 (.split 0 gf11R0C10P102 (.split 1 gf11R0C10P103 gf11R0C10P104)) (.split 0 gf11R0C10P105 (.split 0 gf11R0C10P106 (.split 1 gf11R0C10P107 gf11R0C10P108))))))
theorem gf11R0C10K6_ok : gf11R0C10K6.valid (fun B w=>(gf11Checker (dualRow 0) (12/25) (18/25)) B w=true) ((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1) := ⟨⟨⟨⟨gf11R0C10P90_ok,gf11R0C10P91_ok⟩,⟨gf11R0C10P92_ok,gf11R0C10P93_ok⟩⟩,⟨⟨gf11R0C10P94_ok,gf11R0C10P95_ok⟩,⟨gf11R0C10P96_ok,gf11R0C10P97_ok⟩⟩⟩,⟨⟨⟨gf11R0C10P98_ok,gf11R0C10P99_ok⟩,⟨gf11R0C10P100_ok,gf11R0C10P101_ok⟩⟩,⟨⟨gf11R0C10P102_ok,⟨gf11R0C10P103_ok,gf11R0C10P104_ok⟩⟩,⟨gf11R0C10P105_ok,⟨gf11R0C10P106_ok,⟨gf11R0C10P107_ok,gf11R0C10P108_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R0C10K6_ok
end HTTrees.SpectralCert
