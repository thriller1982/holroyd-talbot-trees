module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C6P41 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P41_ok :
    gf11R0C6P41.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P42 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P42_ok :
    gf11R0C6P42.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P43 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P43_ok :
    gf11R0C6P43.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P44 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P44_ok :
    gf11R0C6P44.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P45 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P45_ok :
    gf11R0C6P45.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((59/20),(483/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P46 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P46_ok :
    gf11R0C6P46.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((483/160),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P47 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P47_ok :
    gf11R0C6P47.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P48 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P48_ok :
    gf11R0C6P48.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P49 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P49_ok :
    gf11R0C6P49.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P50 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P50_ok :
    gf11R0C6P50.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P51 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P51_ok :
    gf11R0C6P51.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P52 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P52_ok :
    gf11R0C6P52.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((247/80),(101/32)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P53 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P53_ok :
    gf11R0C6P53.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((101/32),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C6K3 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 0 gf11R0C6P41 gf11R0C6P42) (.split 0 (.split 1 gf11R0C6P43 gf11R0C6P44) (.split 1 gf11R0C6P45 gf11R0C6P46))) (.split 0 (.split 0 gf11R0C6P47 (.split 1 gf11R0C6P48 gf11R0C6P49)) (.split 0 (.split 1 gf11R0C6P50 gf11R0C6P51) (.split 1 gf11R0C6P52 gf11R0C6P53))))
theorem gf11R0C6K3_ok : gf11R0C6K3.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitLo 1) := ⟨⟨⟨gf11R0C6P41_ok,gf11R0C6P42_ok⟩,⟨⟨gf11R0C6P43_ok,gf11R0C6P44_ok⟩,⟨gf11R0C6P45_ok,gf11R0C6P46_ok⟩⟩⟩,⟨⟨gf11R0C6P47_ok,⟨gf11R0C6P48_ok,gf11R0C6P49_ok⟩⟩,⟨⟨gf11R0C6P50_ok,gf11R0C6P51_ok⟩,⟨gf11R0C6P52_ok,gf11R0C6P53_ok⟩⟩⟩⟩
#print axioms gf11R0C6K3_ok
end HTTrees.SpectralCert
