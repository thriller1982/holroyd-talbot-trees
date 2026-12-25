module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C8P22 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P22_ok :
    gf11R0C8P22.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P23 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C8P23_ok :
    gf11R0C8P23.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P24_ok :
    gf11R0C8P24.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P25_ok :
    gf11R0C8P25.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P26_ok :
    gf11R0C8P26.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P27_ok :
    gf11R0C8P27.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P28_ok :
    gf11R0C8P28.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P29_ok :
    gf11R0C8P29.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P30_ok :
    gf11R0C8P30.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P31 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P31_ok :
    gf11R0C8P31.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P32_ok :
    gf11R0C8P32.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P33 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P33_ok :
    gf11R0C8P33.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P34_ok :
    gf11R0C8P34.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P35_ok :
    gf11R0C8P35.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P36_ok :
    gf11R0C8P36.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P37_ok :
    gf11R0C8P37.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P38_ok :
    gf11R0C8P38.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P39_ok :
    gf11R0C8P39.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C8P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C8P40_ok :
    gf11R0C8P40.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (47/100) (141/200)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C8K1 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 gf11R0C8P22 (.split 1 gf11R0C8P23 gf11R0C8P24)) (.split 0 (.split 0 (.split 1 gf11R0C8P25 gf11R0C8P26) (.split 1 gf11R0C8P27 gf11R0C8P28)) (.split 1 gf11R0C8P29 gf11R0C8P30))) (.split 1 (.split 0 (.split 1 gf11R0C8P31 gf11R0C8P32) (.split 1 gf11R0C8P33 gf11R0C8P34)) (.split 0 (.split 1 gf11R0C8P35 gf11R0C8P36) (.split 1 (.split 0 gf11R0C8P37 gf11R0C8P38) (.split 0 gf11R0C8P39 gf11R0C8P40)))))
theorem gf11R0C8K1_ok : gf11R0C8K1.valid (fun B w=>(gf11Checker (dualRow 0) (47/100) (141/200)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R0C8P22_ok,⟨gf11R0C8P23_ok,gf11R0C8P24_ok⟩⟩,⟨⟨⟨gf11R0C8P25_ok,gf11R0C8P26_ok⟩,⟨gf11R0C8P27_ok,gf11R0C8P28_ok⟩⟩,⟨gf11R0C8P29_ok,gf11R0C8P30_ok⟩⟩⟩,⟨⟨⟨gf11R0C8P31_ok,gf11R0C8P32_ok⟩,⟨gf11R0C8P33_ok,gf11R0C8P34_ok⟩⟩,⟨⟨gf11R0C8P35_ok,gf11R0C8P36_ok⟩,⟨⟨gf11R0C8P37_ok,gf11R0C8P38_ok⟩,⟨gf11R0C8P39_ok,gf11R0C8P40_ok⟩⟩⟩⟩⟩
#print axioms gf11R0C8K1_ok
end HTTrees.SpectralCert
