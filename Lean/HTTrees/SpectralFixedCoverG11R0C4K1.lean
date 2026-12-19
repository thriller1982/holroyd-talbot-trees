module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C4P14 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P14_ok :
    gf11R0C4P14.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P15 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C4P15_ok :
    gf11R0C4P15.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P16_ok :
    gf11R0C4P16.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P17_ok :
    gf11R0C4P17.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P18_ok :
    gf11R0C4P18.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P19_ok :
    gf11R0C4P19.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P20_ok :
    gf11R0C4P20.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P21_ok :
    gf11R0C4P21.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P22_ok :
    gf11R0C4P22.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P23_ok :
    gf11R0C4P23.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P24_ok :
    gf11R0C4P24.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P25_ok :
    gf11R0C4P25.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P26_ok :
    gf11R0C4P26.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P27_ok :
    gf11R0C4P27.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P28_ok :
    gf11R0C4P28.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P29_ok :
    gf11R0C4P29.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P30_ok :
    gf11R0C4P30.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 0) : Box (Fin 3)) = ![((153781/400000),(61769/160000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C4P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C4P31_ok :
    gf11R0C4P31.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (9/20) (17/25)) (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0)=true
  have E : ((((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 0) : Box (Fin 3)) = ![((61769/160000),(19383/50000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C4K1 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R0C4P14 (.split 1 gf11R0C4P15 gf11R0C4P16)) (.split 0 (.split 1 gf11R0C4P17 gf11R0C4P18) (.split 1 gf11R0C4P19 gf11R0C4P20))) (.split 1 (.split 0 (.split 1 gf11R0C4P21 gf11R0C4P22) (.split 1 gf11R0C4P23 gf11R0C4P24)) (.split 0 (.split 1 gf11R0C4P25 gf11R0C4P26) (.split 1 (.split 0 gf11R0C4P27 gf11R0C4P28) (.split 0 gf11R0C4P29 (.split 0 gf11R0C4P30 gf11R0C4P31))))))
theorem gf11R0C4K1_ok : gf11R0C4K1.valid (fun B w=>(gf11Checker (dualRow 0) (9/20) (17/25)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R0C4P14_ok,⟨gf11R0C4P15_ok,gf11R0C4P16_ok⟩⟩,⟨⟨gf11R0C4P17_ok,gf11R0C4P18_ok⟩,⟨gf11R0C4P19_ok,gf11R0C4P20_ok⟩⟩⟩,⟨⟨⟨gf11R0C4P21_ok,gf11R0C4P22_ok⟩,⟨gf11R0C4P23_ok,gf11R0C4P24_ok⟩⟩,⟨⟨gf11R0C4P25_ok,gf11R0C4P26_ok⟩,⟨⟨gf11R0C4P27_ok,gf11R0C4P28_ok⟩,⟨gf11R0C4P29_ok,⟨gf11R0C4P30_ok,gf11R0C4P31_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R0C4K1_ok
end HTTrees.SpectralCert
