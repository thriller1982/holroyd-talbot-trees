module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R0C6P54 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P54_ok :
    gf11R0C6P54.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P55 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P55_ok :
    gf11R0C6P55.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P56 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P56_ok :
    gf11R0C6P56.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P57 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P57_ok :
    gf11R0C6P57.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P58 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P58_ok :
    gf11R0C6P58.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P59 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P59_ok :
    gf11R0C6P59.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P60 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P60_ok :
    gf11R0C6P60.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(527/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P61 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P61_ok :
    gf11R0C6P61.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((129/40),(527/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P62 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P62_ok :
    gf11R0C6P62.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((527/160),(269/80)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P63 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P63_ok :
    gf11R0C6P63.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((527/160),(269/80)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P64 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P64_ok :
    gf11R0C6P64.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((269/80),(549/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P65 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P65_ok :
    gf11R0C6P65.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((549/160),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P66 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P66_ok :
    gf11R0C6P66.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitLo 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(549/160)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P67 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P67_ok :
    gf11R0C6P67.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2)=true
  have E : ((((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1).splitHi 2) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R0C6P68 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R0C6P68_ok :
    gf11R0C6P68.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 0) (23/50) (69/100)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((549/160),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R0C6K4 : Cover (Fin 3) Bool := (.split 0 (.split 1 (.split 0 gf11R0C6P54 gf11R0C6P55) (.split 0 gf11R0C6P56 gf11R0C6P57)) (.split 1 (.split 0 (.split 1 gf11R0C6P58 gf11R0C6P59) (.split 1 (.split 2 gf11R0C6P60 gf11R0C6P61) (.split 2 gf11R0C6P62 gf11R0C6P63))) (.split 0 (.split 1 gf11R0C6P64 gf11R0C6P65) (.split 1 (.split 2 gf11R0C6P66 gf11R0C6P67) gf11R0C6P68))))
theorem gf11R0C6K4_ok : gf11R0C6K4.valid (fun B w=>(gf11Checker (dualRow 0) (23/50) (69/100)) B w=true) ((((rootG11.splitLo 1).splitHi 1).splitHi 0).splitHi 1) := ⟨⟨⟨gf11R0C6P54_ok,gf11R0C6P55_ok⟩,⟨gf11R0C6P56_ok,gf11R0C6P57_ok⟩⟩,⟨⟨⟨gf11R0C6P58_ok,gf11R0C6P59_ok⟩,⟨⟨gf11R0C6P60_ok,gf11R0C6P61_ok⟩,⟨gf11R0C6P62_ok,gf11R0C6P63_ok⟩⟩⟩,⟨⟨gf11R0C6P64_ok,gf11R0C6P65_ok⟩,⟨⟨gf11R0C6P66_ok,gf11R0C6P67_ok⟩,gf11R0C6P68_ok⟩⟩⟩⟩
#print axioms gf11R0C6K4_ok
end HTTrees.SpectralCert
