module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C11P26 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C11P26_ok :
    gf11R0C11P26.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((12/5),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P27_ok :
    gf11R0C11P27.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P28_ok :
    gf11R0C11P28.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P29_ok :
    gf11R0C11P29.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P30 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P30_ok :
    gf11R0C11P30.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P31 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C11P31_ok :
    gf11R0C11P31.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P32 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P32_ok :
    gf11R0C11P32.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P33 : Cover (Fin 3) Bool := (.checked true)
private theorem gf11R0C11P33_ok :
    gf11R0C11P33.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change skipG11 ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((12/5),(79/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P34 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P34_ok :
    gf11R0C11P34.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((79/32),(203/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P35 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P35_ok :
    gf11R0C11P35.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P36 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P36_ok :
    gf11R0C11P36.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P37 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P37_ok :
    gf11R0C11P37.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((203/80),(417/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P38 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P38_ok :
    gf11R0C11P38.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((417/160),(107/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P39 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P39_ok :
    gf11R0C11P39.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((107/40),(439/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P40 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P40_ok :
    gf11R0C11P40.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((439/160),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P41_ok :
    gf11R0C11P41.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P42_ok :
    gf11R0C11P42.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P43_ok :
    gf11R0C11P43.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P44_ok :
    gf11R0C11P44.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((107/40),(45/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P45_ok :
    gf11R0C11P45.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((45/16),(461/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C11P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C11P46_ok :
    gf11R0C11P46.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (489/1000) (18/25)) (((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((461/160),(59/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C11K2 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 gf11R0C11P26 (.split 0 (.split 1 gf11R0C11P27 gf11R0C11P28) (.split 1 gf11R0C11P29 gf11R0C11P30))) (.split 1 (.split 0 (.split 1 gf11R0C11P31 gf11R0C11P32) (.split 1 gf11R0C11P33 gf11R0C11P34)) (.split 0 (.split 1 gf11R0C11P35 gf11R0C11P36) (.split 1 gf11R0C11P37 gf11R0C11P38)))) (.split 0 (.split 1 (.split 1 gf11R0C11P39 gf11R0C11P40) (.split 1 gf11R0C11P41 gf11R0C11P42)) (.split 1 (.split 0 gf11R0C11P43 gf11R0C11P44) (.split 1 gf11R0C11P45 gf11R0C11P46))))
theorem gf11R0C11K2_ok : gf11R0C11K2.valid (fun B w=>(gf11Checker (dualRow 0) (489/1000) (18/25)) B w=true) (((rootG11.splitLo 1).splitLo 1).splitHi 0) := ⟨⟨⟨gf11R0C11P26_ok,⟨⟨gf11R0C11P27_ok,gf11R0C11P28_ok⟩,⟨gf11R0C11P29_ok,gf11R0C11P30_ok⟩⟩⟩,⟨⟨⟨gf11R0C11P31_ok,gf11R0C11P32_ok⟩,⟨gf11R0C11P33_ok,gf11R0C11P34_ok⟩⟩,⟨⟨gf11R0C11P35_ok,gf11R0C11P36_ok⟩,⟨gf11R0C11P37_ok,gf11R0C11P38_ok⟩⟩⟩⟩,⟨⟨⟨gf11R0C11P39_ok,gf11R0C11P40_ok⟩,⟨gf11R0C11P41_ok,gf11R0C11P42_ok⟩⟩,⟨⟨gf11R0C11P43_ok,gf11R0C11P44_ok⟩,⟨gf11R0C11P45_ok,gf11R0C11P46_ok⟩⟩⟩⟩
#print axioms gf11R0C11K2_ok
end HTTrees.SpectralCert
