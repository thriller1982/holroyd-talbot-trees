module

public import HTTrees.SpectralTightG11

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R3C0P10 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P10_ok :
    gf11R3C0P10.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P11 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P11_ok :
    gf11R3C0P11.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P12 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P12_ok :
    gf11R3C0P12.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P13 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P13_ok :
    gf11R3C0P13.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P14 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P14_ok :
    gf11R3C0P14.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(19383/50000)),((59/20),(247/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P15 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P15_ok :
    gf11R3C0P15.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P16 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P16_ok :
    gf11R3C0P16.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((247/80),(129/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P17 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P17_ok :
    gf11R3C0P17.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P18 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P18_ok :
    gf11R3C0P18.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P19 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P19_ok :
    gf11R3C0P19.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((181/500),(73683/200000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P20 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P20_ok :
    gf11R3C0P20.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((73683/200000),(37483/100000)),((269/80),(7/2)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P21 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P21_ok :
    gf11R3C0P21.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((129/40),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P22 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P22_ok :
    gf11R3C0P22.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((129/40),(527/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P23 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P23_ok :
    gf11R3C0P23.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((527/160),(269/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P24 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P24_ok :
    gf11R3C0P24.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitLo 2) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P25 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P25_ok :
    gf11R3C0P25.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((269/80),(549/160)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P26 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P26_ok :
    gf11R3C0P26.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0).splitHi 2).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P27 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P27_ok :
    gf11R3C0P27.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) (((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((269/80),(549/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P28 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P28_ok :
    gf11R3C0P28.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitLo 2) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((549/160),(7/2)),((0/1),(1/124))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R3C0P29 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R3C0P29_ok :
    gf11R3C0P29.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2) := by
  change certifiedFixed (Expr.g11TightExpr (dualRow 3) (43/100) (131/200)) ((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2)=true
  have E : (((((((((rootG11.splitLo 1).splitHi 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1).splitHi 2) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((549/160),(7/2)),((1/124),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R3C0K1 : Cover (Fin 3) Bool := (.split 1 (.split 0 (.split 1 (.split 0 gf11R3C0P10 gf11R3C0P11) (.split 0 gf11R3C0P12 gf11R3C0P13)) (.split 1 gf11R3C0P14 (.split 0 gf11R3C0P15 gf11R3C0P16))) (.split 0 (.split 1 (.split 0 gf11R3C0P17 gf11R3C0P18) (.split 0 gf11R3C0P19 gf11R3C0P20)) (.split 1 (.split 0 gf11R3C0P21 (.split 1 gf11R3C0P22 gf11R3C0P23)) (.split 0 (.split 2 gf11R3C0P24 (.split 1 gf11R3C0P25 gf11R3C0P26)) (.split 1 gf11R3C0P27 (.split 2 gf11R3C0P28 gf11R3C0P29))))))
theorem gf11R3C0K1_ok : gf11R3C0K1.valid (fun B w=>(gf11TightChecker (dualRow 3) (43/100) (131/200)) B w=true) ((rootG11.splitLo 1).splitHi 1) := ⟨⟨⟨⟨gf11R3C0P10_ok,gf11R3C0P11_ok⟩,⟨gf11R3C0P12_ok,gf11R3C0P13_ok⟩⟩,⟨gf11R3C0P14_ok,⟨gf11R3C0P15_ok,gf11R3C0P16_ok⟩⟩⟩,⟨⟨⟨gf11R3C0P17_ok,gf11R3C0P18_ok⟩,⟨gf11R3C0P19_ok,gf11R3C0P20_ok⟩⟩,⟨⟨gf11R3C0P21_ok,⟨gf11R3C0P22_ok,gf11R3C0P23_ok⟩⟩,⟨⟨gf11R3C0P24_ok,⟨gf11R3C0P25_ok,gf11R3C0P26_ok⟩⟩,⟨gf11R3C0P27_ok,⟨gf11R3C0P28_ok,gf11R3C0P29_ok⟩⟩⟩⟩⟩⟩
#print axioms gf11R3C0K1_ok
end HTTrees.SpectralCert
