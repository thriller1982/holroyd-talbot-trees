module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option cbv.maxSteps 800000
def gf11R2C10P179 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P179_ok :
    gf11R2C10P179.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P180 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P180_ok :
    gf11R2C10P180.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((7/2),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P181 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P181_ok :
    gf11R2C10P181.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(30243/80000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P182 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P182_ok :
    gf11R2C10P182.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitLo 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((30243/80000),(76249/200000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P183 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P183_ok :
    gf11R2C10P183.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P184 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P184_ok :
    gf11R2C10P184.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P185 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P185_ok :
    gf11R2C10P185.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((7/2),(571/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P186 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P186_ok :
    gf11R2C10P186.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((571/160),(291/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P187 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P187_ok :
    gf11R2C10P187.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((291/80),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P188 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P188_ok :
    gf11R2C10P188.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((291/80),(593/160)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P189 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P189_ok :
    gf11R2C10P189.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1)=true
  have E : (((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitLo 1).splitHi 0).splitHi 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((593/160),(151/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P190 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P190_ok :
    gf11R2C10P190.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P191 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P191_ok :
    gf11R2C10P191.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P192 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P192_ok :
    gf11R2C10P192.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P193 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P193_ok :
    gf11R2C10P193.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitLo 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((151/40),(313/80)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P194 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P194_ok :
    gf11R2C10P194.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((76249/200000),(153781/400000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P195 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P195_ok :
    gf11R2C10P195.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0)=true
  have E : ((((((((rootG11.splitHi 1).splitHi 0).splitLo 1).splitHi 1).splitHi 0).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((153781/400000),(19383/50000)),((313/80),(81/20)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P196 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P196_ok :
    gf11R2C10P196.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitLo 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P197 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P197_ok :
    gf11R2C10P197.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitLo 0).splitHi 1) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P198 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P198_ok :
    gf11R2C10P198.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitLo 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((81/20),(67/16)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P199 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P199_ok :
    gf11R2C10P199.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1)=true
  have E : (((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitLo 1).splitHi 0).splitHi 1) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((67/16),(173/40)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P200 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P200_ok :
    gf11R2C10P200.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitLo 0) : Box (Fin 3)) = ![((37483/100000),(76249/200000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel

def gf11R2C10P201 : Cover (Fin 3) Bool := (.checked false)
private theorem gf11R2C10P201_ok :
    gf11R2C10P201.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) := by
  change certifiedFixed (Expr.g11Expr (dualRow 2) (12/25) (18/25)) (((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0)=true
  have E : ((((((rootG11.splitHi 1).splitHi 0).splitHi 1).splitHi 1).splitHi 0) : Box (Fin 3)) = ![((76249/200000),(19383/50000)),((173/40),(23/5)),((0/1),(1/62))] := by
    funext j
    fin_cases j <;> decide +kernel
  rw [E]
  decide +kernel
def gf11R2C10K14 : Cover (Fin 3) Bool := (.split 1 (.split 1 (.split 0 (.split 1 (.split 0 gf11R2C10P179 gf11R2C10P180) (.split 0 gf11R2C10P181 gf11R2C10P182)) (.split 1 (.split 0 (.split 1 gf11R2C10P183 gf11R2C10P184) (.split 1 gf11R2C10P185 gf11R2C10P186)) (.split 0 gf11R2C10P187 (.split 1 gf11R2C10P188 gf11R2C10P189)))) (.split 0 (.split 1 gf11R2C10P190 gf11R2C10P191) (.split 1 (.split 0 gf11R2C10P192 gf11R2C10P193) (.split 0 gf11R2C10P194 gf11R2C10P195)))) (.split 1 (.split 0 (.split 1 gf11R2C10P196 gf11R2C10P197) (.split 1 gf11R2C10P198 gf11R2C10P199)) (.split 0 gf11R2C10P200 gf11R2C10P201)))
theorem gf11R2C10K14_ok : gf11R2C10K14.valid (fun B w=>(gf11Checker (dualRow 2) (12/25) (18/25)) B w=true) ((rootG11.splitHi 1).splitHi 0) := ⟨⟨⟨⟨⟨gf11R2C10P179_ok,gf11R2C10P180_ok⟩,⟨gf11R2C10P181_ok,gf11R2C10P182_ok⟩⟩,⟨⟨⟨gf11R2C10P183_ok,gf11R2C10P184_ok⟩,⟨gf11R2C10P185_ok,gf11R2C10P186_ok⟩⟩,⟨gf11R2C10P187_ok,⟨gf11R2C10P188_ok,gf11R2C10P189_ok⟩⟩⟩⟩,⟨⟨gf11R2C10P190_ok,gf11R2C10P191_ok⟩,⟨⟨gf11R2C10P192_ok,gf11R2C10P193_ok⟩,⟨gf11R2C10P194_ok,gf11R2C10P195_ok⟩⟩⟩⟩,⟨⟨⟨gf11R2C10P196_ok,gf11R2C10P197_ok⟩,⟨gf11R2C10P198_ok,gf11R2C10P199_ok⟩⟩,⟨gf11R2C10P200_ok,gf11R2C10P201_ok⟩⟩⟩
#print axioms gf11R2C10K14_ok
end HTTrees.SpectralCert
