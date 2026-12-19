module

public import HTTrees.CertJ2R1Chunk1
public import HTTrees.CertJ2R1Chunk2
public import HTTrees.CertJ2R1Chunk3
public import HTTrees.CertJ2R1Chunk4
public import HTTrees.CertJ2R1Chunk5
public import HTTrees.CertJ2R1Chunk6
public import HTTrees.CertJ2R1Chunk7
public import HTTrees.CertJ2R1Chunk8
public import HTTrees.CertJ2R1Chunk9
public import HTTrees.CertJ2R1Chunk10
public import HTTrees.CertJ2R1Chunk11
public import HTTrees.CertJ2R1Chunk12
public import HTTrees.CertJ2R1Chunk13
public import HTTrees.CertJ2R1Chunk14
public import HTTrees.CertJ2R1Chunk15
public import HTTrees.CertJ2R1Chunk16
public import HTTrees.CertJ2R1Chunk17
public import HTTrees.CertJ2R1Chunk18
public import HTTrees.CertJ2R1Chunk19
public import HTTrees.CertJ2R1Chunk20
public import HTTrees.CertJ2R1Chunk21
public import HTTrees.CertJ2R1Chunk22
public import HTTrees.CertJ2R1Chunk23
public import HTTrees.CertJ2R1Chunk24
public import HTTrees.CertJ2R1Chunk25
public import HTTrees.CertJ2R1Chunk26
public import HTTrees.CertJ2R1Chunk27
public import HTTrees.CertJ2R1Chunk28
public import HTTrees.CertJ2R1Chunk29
public import HTTrees.CertJ2R1Chunk30
public import HTTrees.CertJ2R1Chunk31
public import HTTrees.CertJ2R1Chunk32
public import HTTrees.CertJ2R1Chunk33
public import HTTrees.CertJ2R1Chunk34
public import HTTrees.CertJ2R1Chunk35
public import HTTrees.CertJ2R1Chunk36
public import HTTrees.CertJ2R1Chunk37
public import HTTrees.CertJ2R1Chunk38
public import HTTrees.CertJ2R1Chunk39
public import HTTrees.CertJ2R1Chunk40
public import HTTrees.CertJ2R1Chunk41
public import HTTrees.CertJ2R1Chunk42
public import HTTrees.CertJ2R1Chunk43
public import HTTrees.CertJ2R1Chunk44
public import HTTrees.CertJ2R1Chunk45
public import HTTrees.CertJ2R1Chunk46
public import HTTrees.CertJ2R1Chunk47
public import HTTrees.CertJ2R1Chunk48
public import HTTrees.CertJ2R1Chunk49
public import HTTrees.CertJ2R1Chunk50
public import HTTrees.CertJ2R1Chunk51
public import HTTrees.CertJ2R1Chunk52
public import HTTrees.CertJ2R1Chunk53
public import HTTrees.CertJ2R1Chunk54
public import HTTrees.CertJ2R1Chunk55
public import HTTrees.CertJ2R1Chunk56
public import HTTrees.CertJ2R1Chunk57
public import HTTrees.CertJ2R1Chunk58
public import HTTrees.CertJ2R1Chunk59
public import HTTrees.CertJ2R1Chunk60
public import HTTrees.CertJ2R1Chunk61
public import HTTrees.CertJ2R1Chunk62
public import HTTrees.CertJ2R1Chunk63
public import HTTrees.CertJ2R1Chunk64
public import HTTrees.CertJ2R1Chunk65
public import HTTrees.CertJ2R1Chunk66
public import HTTrees.CertJ2R1Chunk67
public import HTTrees.CertJ2R1Chunk68
public import HTTrees.CertJ2R1Chunk69
public import HTTrees.CertJ2R1Chunk70

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n100111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1001110T n1001111T
theorem n100111V : n100111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n100111B := by
  change _ ∧ n1001110T.valid _ _ (n100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1001111T.valid _ _ (n100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1001110B := by funext i; fin_cases i <;> rfl
  have R : n100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001110V,n1001111V⟩

def n10011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(1024,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n100110T n100111T
theorem n10011V : n10011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10011B := by
  change _ ∧ n100110T.valid _ _ (n10011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n100111T.valid _ _ (n10011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n100110B := by funext i; fin_cases i <;> rfl
  have R : n10011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100110V,n100111V⟩

def n1001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10010T n10011T
theorem n1001V : n1001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1001B := by
  change _ ∧ n10010T.valid _ _ (n1001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10011T.valid _ _ (n1001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10010B := by funext i; fin_cases i <;> rfl
  have R : n1001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10010V,n10011V⟩

def n100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1000T n1001T
theorem n100V : n100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n100B := by
  change _ ∧ n1000T.valid _ _ (n100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1001T.valid _ _ (n100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1000B := by funext i; fin_cases i <;> rfl
  have R : n100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000V,n1001V⟩

def n101000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(512,1024),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010001110T n1010001111T
theorem n101000111V : n101000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101000111B := by
  change _ ∧ n1010001110T.valid _ _ (n101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010001111T.valid _ _ (n101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010001110B := by funext i; fin_cases i <;> rfl
  have R : n101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010001110V,n1010001111V⟩

def n10100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(512,1024),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101000110T n101000111T
theorem n10100011V : n10100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10100011B := by
  change _ ∧ n101000110T.valid _ _ (n10100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101000111T.valid _ _ (n10100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101000110B := by funext i; fin_cases i <;> rfl
  have R : n10100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101000110V,n101000111V⟩

def n1010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(0,1024),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10100010T n10100011T
theorem n1010001V : n1010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010001B := by
  change _ ∧ n10100010T.valid _ _ (n1010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10100011T.valid _ _ (n1010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10100010B := by funext i; fin_cases i <;> rfl
  have R : n1010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10100010V,n10100011V⟩

def n101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(0,1024),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010000T n1010001T
theorem n101000V : n101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101000B := by
  change _ ∧ n1010000T.valid _ _ (n101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010001T.valid _ _ (n101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010000B := by funext i; fin_cases i <;> rfl
  have R : n101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010000V,n1010001V⟩

def n101001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(512,1024),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010011100T n1010011101T
theorem n101001110V : n101001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101001110B := by
  change _ ∧ n1010011100T.valid _ _ (n101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010011101T.valid _ _ (n101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010011100B := by funext i; fin_cases i <;> rfl
  have R : n101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010011100V,n1010011101V⟩

def n10100111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(512,1024),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101001110T n101001111T
theorem n10100111V : n10100111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10100111B := by
  change _ ∧ n101001110T.valid _ _ (n10100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101001111T.valid _ _ (n10100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101001110B := by funext i; fin_cases i <;> rfl
  have R : n10100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101001110V,n101001111V⟩

def n1010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(0,1024),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10100110T n10100111T
theorem n1010011V : n1010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010011B := by
  change _ ∧ n10100110T.valid _ _ (n1010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10100111T.valid _ _ (n1010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10100110B := by funext i; fin_cases i <;> rfl
  have R : n1010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10100110V,n10100111V⟩

def n101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(0,1024),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010010T n1010011T
theorem n101001V : n101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101001B := by
  change _ ∧ n1010010T.valid _ _ (n101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010011T.valid _ _ (n101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010010B := by funext i; fin_cases i <;> rfl
  have R : n101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010010V,n1010011V⟩

def n10100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(0,1024),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101000T n101001T
theorem n10100V : n10100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10100B := by
  change _ ∧ n101000T.valid _ _ (n10100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101001T.valid _ _ (n10100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101000B := by funext i; fin_cases i <;> rfl
  have R : n10100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101000V,n101001V⟩

def n1010101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1024,1536),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101010110T n10101010111T
theorem n1010101011V : n1010101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101011B := by
  change _ ∧ n10101010110T.valid _ _ (n1010101011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101010111T.valid _ _ (n1010101011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101010110B := by funext i; fin_cases i <;> rfl
  have R : n1010101011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101010110V,n10101010111V⟩

def n101010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,1536),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101010T n1010101011T
theorem n101010101V : n101010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010101B := by
  change _ ∧ n1010101010T.valid _ _ (n101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101011T.valid _ _ (n101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101010B := by funext i; fin_cases i <;> rfl
  have R : n101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101010V,n1010101011V⟩

def n10101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,1536),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010100T n101010101T
theorem n10101010V : n10101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101010B := by
  change _ ∧ n101010100T.valid _ _ (n10101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010101T.valid _ _ (n10101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010100B := by funext i; fin_cases i <;> rfl
  have R : n10101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010100V,n101010101V⟩

def n101010110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101101010T n1010101101011T
theorem n101010110101V : n101010110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110101B := by
  change _ ∧ n1010101101010T.valid _ _ (n101010110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101011T.valid _ _ (n101010110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101101010B := by funext i; fin_cases i <;> rfl
  have R : n101010110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101101010V,n1010101101011V⟩

def n10101011010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110100T n101010110101T
theorem n10101011010V : n10101011010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011010B := by
  change _ ∧ n101010110100T.valid _ _ (n10101011010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010110101T.valid _ _ (n10101011010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110100B := by funext i; fin_cases i <;> rfl
  have R : n10101011010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110100V,n101010110101V⟩

def n101010110111011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2496,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110111011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101101110110110T n1010101101110110111T
theorem n101010110111011011V : n101010110111011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110111011011B := by
  change _ ∧ n1010101101110110110T.valid _ _ (n101010110111011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101110110111T.valid _ _ (n101010110111011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110111011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101101110110110B := by funext i; fin_cases i <;> rfl
  have R : n101010110111011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101101110110110V,n1010101101110110111V⟩

def n10101011011101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011011101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110111011010T n101010110111011011T
theorem n10101011011101101V : n10101011011101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011011101101B := by
  change _ ∧ n101010110111011010T.valid _ _ (n10101011011101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010110111011011T.valid _ _ (n10101011011101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011011101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110111011010B := by funext i; fin_cases i <;> rfl
  have R : n10101011011101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010110111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110111011010V,n101010110111011011V⟩

def n1010101101110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1920,2048),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101101110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011011101100T n10101011011101101T
theorem n1010101101110110V : n1010101101110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101101110110B := by
  change _ ∧ n10101011011101100T.valid _ _ (n1010101101110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011011101101T.valid _ _ (n1010101101110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101101110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011011101100B := by funext i; fin_cases i <;> rfl
  have R : n1010101101110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011011101100V,n10101011011101101V⟩

def n101010110111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101101110110T n1010101101110111T
theorem n101010110111011V : n101010110111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110111011B := by
  change _ ∧ n1010101101110110T.valid _ _ (n101010110111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101110111T.valid _ _ (n101010110111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101101110110B := by funext i; fin_cases i <;> rfl
  have R : n101010110111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101101110110V,n1010101101110111V⟩

def n10101011011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110111010T n101010110111011T
theorem n10101011011101V : n10101011011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011011101B := by
  change _ ∧ n101010110111010T.valid _ _ (n10101011011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010110111011T.valid _ _ (n10101011011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110111010B := by funext i; fin_cases i <;> rfl
  have R : n10101011011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110111010V,n101010110111011V⟩

def n1010101101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011011100T n10101011011101T
theorem n1010101101110V : n1010101101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101101110B := by
  change _ ∧ n10101011011100T.valid _ _ (n1010101101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011011101T.valid _ _ (n1010101101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011011100B := by funext i; fin_cases i <;> rfl
  have R : n1010101101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011011100V,n10101011011101V⟩

def n101010110111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101101111110T n1010101101111111T
theorem n101010110111111V : n101010110111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110111111B := by
  change _ ∧ n1010101101111110T.valid _ _ (n101010110111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101111111T.valid _ _ (n101010110111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101101111110B := by funext i; fin_cases i <;> rfl
  have R : n101010110111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101101111110V,n1010101101111111V⟩

def n10101011011111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011011111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110111110T n101010110111111T
theorem n10101011011111V : n10101011011111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011011111B := by
  change _ ∧ n101010110111110T.valid _ _ (n10101011011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010110111111T.valid _ _ (n10101011011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110111110V,n101010110111111V⟩

def n1010101101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1792,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011011110T n10101011011111T
theorem n1010101101111V : n1010101101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101101111B := by
  change _ ∧ n10101011011110T.valid _ _ (n1010101101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011011111T.valid _ _ (n1010101101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011011110B := by funext i; fin_cases i <;> rfl
  have R : n1010101101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011011110V,n10101011011111V⟩

def n101010110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101101110T n1010101101111T
theorem n101010110111V : n101010110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110111B := by
  change _ ∧ n1010101101110T.valid _ _ (n101010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101111T.valid _ _ (n101010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101101110B := by funext i; fin_cases i <;> rfl
  have R : n101010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101101110V,n1010101101111V⟩

def n10101011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110110T n101010110111T
theorem n10101011011V : n10101011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011011B := by
  change _ ∧ n101010110110T.valid _ _ (n10101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010110111T.valid _ _ (n10101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110110B := by funext i; fin_cases i <;> rfl
  have R : n10101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110110V,n101010110111V⟩

def n1010101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011010T n10101011011T
theorem n1010101101V : n1010101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101101B := by
  change _ ∧ n10101011010T.valid _ _ (n1010101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011011T.valid _ _ (n1010101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011010B := by funext i; fin_cases i <;> rfl
  have R : n1010101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011010V,n10101011011V⟩

def n101010110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101100T n1010101101T
theorem n101010110V : n101010110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010110B := by
  change _ ∧ n1010101100T.valid _ _ (n101010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101101T.valid _ _ (n101010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101100B := by funext i; fin_cases i <;> rfl
  have R : n101010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101100V,n1010101101V⟩

def n101010111000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1664,1792),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110001110T n1010101110001111T
theorem n101010111000111V : n101010111000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111000111B := by
  change _ ∧ n1010101110001110T.valid _ _ (n101010111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110001111T.valid _ _ (n101010111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110001110B := by funext i; fin_cases i <;> rfl
  have R : n101010111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110001110V,n1010101110001111V⟩

def n10101011100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1664,1792),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111000110T n101010111000111T
theorem n10101011100011V : n10101011100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011100011B := by
  change _ ∧ n101010111000110T.valid _ _ (n10101011100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111000111T.valid _ _ (n10101011100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111000110B := by funext i; fin_cases i <;> rfl
  have R : n10101011100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111000110V,n101010111000111V⟩

def n1010101110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1536,1792),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011100010T n10101011100011T
theorem n1010101110001V : n1010101110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110001B := by
  change _ ∧ n10101011100010T.valid _ _ (n1010101110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011100011T.valid _ _ (n1010101110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011100010B := by funext i; fin_cases i <;> rfl
  have R : n1010101110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011100010V,n10101011100011V⟩

def n101010111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1536,1792),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110000T n1010101110001T
theorem n101010111000V : n101010111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111000B := by
  change _ ∧ n1010101110000T.valid _ _ (n101010111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110001T.valid _ _ (n101010111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110000B := by funext i; fin_cases i <;> rfl
  have R : n101010111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110000V,n1010101110001V⟩

def n101010111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1536,1792),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110010T n1010101110011T
theorem n101010111001V : n101010111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111001B := by
  change _ ∧ n1010101110010T.valid _ _ (n101010111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110011T.valid _ _ (n101010111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110010B := by funext i; fin_cases i <;> rfl
  have R : n101010111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110010V,n1010101110011V⟩

def n10101011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1536,1792),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111000T n101010111001T
theorem n10101011100V : n10101011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011100B := by
  change _ ∧ n101010111000T.valid _ _ (n10101011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111001T.valid _ _ (n10101011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111000B := by funext i; fin_cases i <;> rfl
  have R : n10101011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111000V,n101010111001V⟩

def n101010111010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,1920),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101010T n1010101110101011T
theorem n101010111010101V : n101010111010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010101B := by
  change _ ∧ n1010101110101010T.valid _ _ (n101010111010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101011T.valid _ _ (n101010111010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101010B := by funext i; fin_cases i <;> rfl
  have R : n101010111010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101010V,n1010101110101011V⟩

def n10101011101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,1920),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010100T n101010111010101T
theorem n10101011101010V : n10101011101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101010B := by
  change _ ∧ n101010111010100T.valid _ _ (n10101011101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010101T.valid _ _ (n10101011101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010100B := by funext i; fin_cases i <;> rfl
  have R : n10101011101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010100V,n101010111010101V⟩

def n101010111010110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1984,2048),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101100110T n1010101110101100111T
theorem n101010111010110011V : n101010111010110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010110011B := by
  change _ ∧ n1010101110101100110T.valid _ _ (n101010111010110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101100111T.valid _ _ (n101010111010110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101100110B := by funext i; fin_cases i <;> rfl
  have R : n101010111010110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101100110V,n1010101110101100111V⟩

def n10101011101011001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1984,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010110010T n101010111010110011T
theorem n10101011101011001V : n10101011101011001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011001B := by
  change _ ∧ n101010111010110010T.valid _ _ (n10101011101011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010110011T.valid _ _ (n10101011101011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010110010B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010110010V,n101010111010110011V⟩

def n1010101110101100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101011000T n10101011101011001T
theorem n1010101110101100V : n1010101110101100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101100B := by
  change _ ∧ n10101011101011000T.valid _ _ (n1010101110101100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011001T.valid _ _ (n1010101110101100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101011000B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101011000V,n10101011101011001V⟩

def n101010111010110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2560,2624)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101101100T n1010101110101101101T
theorem n101010111010110110V : n101010111010110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010110110B := by
  change _ ∧ n1010101110101101100T.valid _ _ (n101010111010110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101101101T.valid _ _ (n101010111010110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101101100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101101100V,n1010101110101101101V⟩

def n101010111010110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010110111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101101110T n1010101110101101111T
theorem n101010111010110111V : n101010111010110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010110111B := by
  change _ ∧ n1010101110101101110T.valid _ _ (n101010111010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101101111T.valid _ _ (n101010111010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101101110B := by funext i; fin_cases i <;> rfl
  have R : n101010111010110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101101110V,n1010101110101101111V⟩

def n10101011101011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010110110T n101010111010110111T
theorem n10101011101011011V : n10101011101011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011011B := by
  change _ ∧ n101010111010110110T.valid _ _ (n10101011101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010110111T.valid _ _ (n10101011101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010110110B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010110110V,n101010111010110111V⟩

def n1010101110101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101011010T n10101011101011011T
theorem n1010101110101101V : n1010101110101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101101B := by
  change _ ∧ n10101011101011010T.valid _ _ (n1010101110101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011011T.valid _ _ (n1010101110101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101011010B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101011010V,n10101011101011011V⟩

def n101010111010110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101100T n1010101110101101T
theorem n101010111010110V : n101010111010110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010110B := by
  change _ ∧ n1010101110101100T.valid _ _ (n101010111010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101101T.valid _ _ (n101010111010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101100V,n1010101110101101V⟩

def n101010111010111010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2016,2048),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101110100100T n1010101110101110100101T
theorem n101010111010111010010V : n101010111010111010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111010010B := by
  change _ ∧ n1010101110101110100100T.valid _ _ (n101010111010111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101110100101T.valid _ _ (n101010111010111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101110100100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101110100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101110100100V,n1010101110101110100101V⟩

def n10101011101011101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2016,2048),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010111010010T n101010111010111010011T
theorem n10101011101011101001V : n10101011101011101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011101001B := by
  change _ ∧ n101010111010111010010T.valid _ _ (n10101011101011101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010111010011T.valid _ _ (n10101011101011101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010111010010B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010111010010V,n101010111010111010011V⟩

def n1010101110101110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(1984,2048),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101011101000T n10101011101011101001T
theorem n1010101110101110100V : n1010101110101110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101110100B := by
  change _ ∧ n10101011101011101000T.valid _ _ (n1010101110101110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011101001T.valid _ _ (n1010101110101110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101011101000B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101011101000V,n10101011101011101001V⟩

def n101010111010111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1984,2048),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101110100T n1010101110101110101T
theorem n101010111010111010V : n101010111010111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111010B := by
  change _ ∧ n1010101110101110100T.valid _ _ (n101010111010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101110101T.valid _ _ (n101010111010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101110100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101110100V,n1010101110101110101V⟩

def n101010111010111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1984,2048),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101110110T n1010101110101110111T
theorem n101010111010111011V : n101010111010111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111011B := by
  change _ ∧ n1010101110101110110T.valid _ _ (n101010111010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101110111T.valid _ _ (n101010111010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101110110B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101110110V,n1010101110101110111V⟩

def n10101011101011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1984,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010111010T n101010111010111011T
theorem n10101011101011101V : n10101011101011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011101B := by
  change _ ∧ n101010111010111010T.valid _ _ (n10101011101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010111011T.valid _ _ (n10101011101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010111010B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010111010V,n101010111010111011V⟩

def n1010101110101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101011100T n10101011101011101T
theorem n1010101110101110V : n1010101110101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101110B := by
  change _ ∧ n10101011101011100T.valid _ _ (n1010101110101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011101T.valid _ _ (n1010101110101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101011100B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101011100V,n10101011101011101V⟩

def n10101011101011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1920,1984),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010111100T n101010111010111101T
theorem n10101011101011110V : n10101011101011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011110B := by
  change _ ∧ n101010111010111100T.valid _ _ (n10101011101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010111101T.valid _ _ (n10101011101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010111100B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010111100V,n101010111010111101V⟩

def n101010111010111110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101111100T n1010101110101111101T
theorem n101010111010111110V : n101010111010111110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111110B := by
  change _ ∧ n1010101110101111100T.valid _ _ (n101010111010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101111101T.valid _ _ (n101010111010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101111100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101111100V,n1010101110101111101V⟩

def n101010111010111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101111110T n1010101110101111111T
theorem n101010111010111111V : n101010111010111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111111B := by
  change _ ∧ n1010101110101111110T.valid _ _ (n101010111010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101111111T.valid _ _ (n101010111010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101111110V,n1010101110101111111V⟩

def n10101011101011111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1984,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010111110T n101010111010111111T
theorem n10101011101011111V : n10101011101011111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011111B := by
  change _ ∧ n101010111010111110T.valid _ _ (n10101011101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010111111T.valid _ _ (n10101011101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010111110V,n101010111010111111V⟩

def n1010101110101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101011110T n10101011101011111T
theorem n1010101110101111V : n1010101110101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101111B := by
  change _ ∧ n10101011101011110T.valid _ _ (n1010101110101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011111T.valid _ _ (n1010101110101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101011110B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101011110V,n10101011101011111V⟩

def n101010111010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110101110T n1010101110101111T
theorem n101010111010111V : n101010111010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010111B := by
  change _ ∧ n1010101110101110T.valid _ _ (n101010111010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101111T.valid _ _ (n101010111010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110101110B := by funext i; fin_cases i <;> rfl
  have R : n101010111010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110101110V,n1010101110101111V⟩

def n10101011101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1920,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010110T n101010111010111T
theorem n10101011101011V : n10101011101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101011B := by
  change _ ∧ n101010111010110T.valid _ _ (n10101011101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111010111T.valid _ _ (n10101011101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010110B := by funext i; fin_cases i <;> rfl
  have R : n10101011101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010110V,n101010111010111V⟩

def n1010101110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101010T n10101011101011T
theorem n1010101110101V : n1010101110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110101B := by
  change _ ∧ n10101011101010T.valid _ _ (n1010101110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101011T.valid _ _ (n1010101110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101010B := by funext i; fin_cases i <;> rfl
  have R : n1010101110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101010V,n10101011101011V⟩

def n101010111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110100T n1010101110101T
theorem n101010111010V : n101010111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111010B := by
  change _ ∧ n1010101110100T.valid _ _ (n101010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110101T.valid _ _ (n101010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110100B := by funext i; fin_cases i <;> rfl
  have R : n101010111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110100V,n1010101110101V⟩

def n101010111011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,1920),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110111000T n1010101110111001T
theorem n101010111011100V : n101010111011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111011100B := by
  change _ ∧ n1010101110111000T.valid _ _ (n101010111011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110111001T.valid _ _ (n101010111011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110111000B := by funext i; fin_cases i <;> rfl
  have R : n101010111011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110111000V,n1010101110111001V⟩

def n10101011101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,1920),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111011100T n101010111011101T
theorem n10101011101110V : n10101011101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101110B := by
  change _ ∧ n101010111011100T.valid _ _ (n10101011101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111011101T.valid _ _ (n10101011101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111011100B := by funext i; fin_cases i <;> rfl
  have R : n10101011101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111011100V,n101010111011101V⟩

def n101010111011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110111100T n1010101110111101T
theorem n101010111011110V : n101010111011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111011110B := by
  change _ ∧ n1010101110111100T.valid _ _ (n101010111011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110111101T.valid _ _ (n101010111011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110111100B := by funext i; fin_cases i <;> rfl
  have R : n101010111011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110111100V,n1010101110111101V⟩

def n10101011101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1920,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111011110T n101010111011111T
theorem n10101011101111V : n10101011101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101111B := by
  change _ ∧ n101010111011110T.valid _ _ (n10101011101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111011111T.valid _ _ (n10101011101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111011110B := by funext i; fin_cases i <;> rfl
  have R : n10101011101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111011110V,n101010111011111V⟩

def n1010101110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011101110T n10101011101111T
theorem n1010101110111V : n1010101110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110111B := by
  change _ ∧ n10101011101110T.valid _ _ (n1010101110111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101111T.valid _ _ (n1010101110111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011101110B := by funext i; fin_cases i <;> rfl
  have R : n1010101110111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011101110V,n10101011101111V⟩

def n101010111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110110T n1010101110111T
theorem n101010111011V : n101010111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111011B := by
  change _ ∧ n1010101110110T.valid _ _ (n101010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101110111T.valid _ _ (n101010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110110B := by funext i; fin_cases i <;> rfl
  have R : n101010111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110110V,n1010101110111V⟩

def n10101011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1792,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111010T n101010111011T
theorem n10101011101V : n10101011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011101B := by
  change _ ∧ n101010111010T.valid _ _ (n10101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111011T.valid _ _ (n10101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111010B := by funext i; fin_cases i <;> rfl
  have R : n10101011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111010V,n101010111011V⟩

def n1010101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011100T n10101011101T
theorem n1010101110V : n1010101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101110B := by
  change _ ∧ n10101011100T.valid _ _ (n1010101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011101T.valid _ _ (n1010101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011100B := by funext i; fin_cases i <;> rfl
  have R : n1010101110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011100V,n10101011101V⟩

def n1010101111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1536,1792),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011110000T n10101011110001T
theorem n1010101111000V : n1010101111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111000B := by
  change _ ∧ n10101011110000T.valid _ _ (n1010101111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011110001T.valid _ _ (n1010101111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011110000B := by funext i; fin_cases i <;> rfl
  have R : n1010101111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011110000V,n10101011110001V⟩

def n101010111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111000T n1010101111001T
theorem n101010111100V : n101010111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111100B := by
  change _ ∧ n1010101111000T.valid _ _ (n101010111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111001T.valid _ _ (n101010111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111000B := by funext i; fin_cases i <;> rfl
  have R : n101010111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111000V,n1010101111001V⟩

def n101010111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111010T n1010101111011T
theorem n101010111101V : n101010111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111101B := by
  change _ ∧ n1010101111010T.valid _ _ (n101010111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111011T.valid _ _ (n101010111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111010B := by funext i; fin_cases i <;> rfl
  have R : n101010111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111010V,n1010101111011V⟩

def n10101011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111100T n101010111101T
theorem n10101011110V : n10101011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011110B := by
  change _ ∧ n101010111100T.valid _ _ (n10101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111101T.valid _ _ (n10101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111100B := by funext i; fin_cases i <;> rfl
  have R : n10101011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111100V,n101010111101V⟩

def n101010111110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,1920),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100000T n1010101111100001T
theorem n101010111110000V : n101010111110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110000B := by
  change _ ∧ n1010101111100000T.valid _ _ (n101010111110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100001T.valid _ _ (n101010111110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100000B := by funext i; fin_cases i <;> rfl
  have R : n101010111110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100000V,n1010101111100001V⟩

def n101010111110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,1920),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100010T n1010101111100011T
theorem n101010111110001V : n101010111110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110001B := by
  change _ ∧ n1010101111100010T.valid _ _ (n101010111110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100011T.valid _ _ (n101010111110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100010B := by funext i; fin_cases i <;> rfl
  have R : n101010111110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100010V,n1010101111100011V⟩

def n10101011111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,1920),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110000T n101010111110001T
theorem n10101011111000V : n10101011111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111000B := by
  change _ ∧ n101010111110000T.valid _ _ (n10101011111000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111110001T.valid _ _ (n10101011111000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110000B := by funext i; fin_cases i <;> rfl
  have R : n10101011111000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110000V,n101010111110001V⟩

def n101010111110010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2560,2624)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100100100T n1010101111100100101T
theorem n101010111110010010V : n101010111110010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110010010B := by
  change _ ∧ n1010101111100100100T.valid _ _ (n101010111110010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100100101T.valid _ _ (n101010111110010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100100100B := by funext i; fin_cases i <;> rfl
  have R : n101010111110010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100100100V,n1010101111100100101V⟩

def n10101011111001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110010010T n101010111110010011T
theorem n10101011111001001V : n10101011111001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111001001B := by
  change _ ∧ n101010111110010010T.valid _ _ (n10101011111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111110010011T.valid _ _ (n10101011111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110010010B := by funext i; fin_cases i <;> rfl
  have R : n10101011111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111110010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110010010V,n101010111110010011V⟩

def n1010101111100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111001000T n10101011111001001T
theorem n1010101111100100V : n1010101111100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111100100B := by
  change _ ∧ n10101011111001000T.valid _ _ (n1010101111100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111001001T.valid _ _ (n1010101111100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111001000B := by funext i; fin_cases i <;> rfl
  have R : n1010101111100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111001000V,n10101011111001001V⟩

def n101010111110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100100T n1010101111100101T
theorem n101010111110010V : n101010111110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110010B := by
  change _ ∧ n1010101111100100T.valid _ _ (n101010111110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100101T.valid _ _ (n101010111110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100100B := by funext i; fin_cases i <;> rfl
  have R : n101010111110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100100V,n1010101111100101V⟩

def n101010111110011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100110110T n1010101111100110111T
theorem n101010111110011011V : n101010111110011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110011011B := by
  change _ ∧ n1010101111100110110T.valid _ _ (n101010111110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100110111T.valid _ _ (n101010111110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100110110B := by funext i; fin_cases i <;> rfl
  have R : n101010111110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100110110V,n1010101111100110111V⟩

def n10101011111001101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111001101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110011010T n101010111110011011T
theorem n10101011111001101V : n10101011111001101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111001101B := by
  change _ ∧ n101010111110011010T.valid _ _ (n10101011111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111110011011T.valid _ _ (n10101011111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110011010B := by funext i; fin_cases i <;> rfl
  have R : n10101011111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110011010V,n101010111110011011V⟩

def n1010101111100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111001100T n10101011111001101T
theorem n1010101111100110V : n1010101111100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111100110B := by
  change _ ∧ n10101011111001100T.valid _ _ (n1010101111100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111001101T.valid _ _ (n1010101111100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111001100B := by funext i; fin_cases i <;> rfl
  have R : n1010101111100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111001100V,n10101011111001101V⟩

def n101010111110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100110T n1010101111100111T
theorem n101010111110011V : n101010111110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110011B := by
  change _ ∧ n1010101111100110T.valid _ _ (n101010111110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111100111T.valid _ _ (n101010111110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100110B := by funext i; fin_cases i <;> rfl
  have R : n101010111110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100110V,n1010101111100111V⟩

def n10101011111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110010T n101010111110011T
theorem n10101011111001V : n10101011111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111001B := by
  change _ ∧ n101010111110010T.valid _ _ (n10101011111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111110011T.valid _ _ (n10101011111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110010B := by funext i; fin_cases i <;> rfl
  have R : n10101011111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110010V,n101010111110011V⟩

def n1010101111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111000T n10101011111001T
theorem n1010101111100V : n1010101111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111100B := by
  change _ ∧ n10101011111000T.valid _ _ (n1010101111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111001T.valid _ _ (n1010101111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111000B := by funext i; fin_cases i <;> rfl
  have R : n1010101111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111000V,n10101011111001V⟩

def n101010111110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111101100T n1010101111101101T
theorem n101010111110110V : n101010111110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110110B := by
  change _ ∧ n1010101111101100T.valid _ _ (n101010111110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111101101T.valid _ _ (n101010111110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111101100B := by funext i; fin_cases i <;> rfl
  have R : n101010111110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111101100V,n1010101111101101V⟩

def n101010111110111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111101110T n1010101111101111T
theorem n101010111110111V : n101010111110111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110111B := by
  change _ ∧ n1010101111101110T.valid _ _ (n101010111110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111101111T.valid _ _ (n101010111110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111101110B := by funext i; fin_cases i <;> rfl
  have R : n101010111110111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111101110V,n1010101111101111V⟩

def n10101011111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110110T n101010111110111T
theorem n10101011111011V : n10101011111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111011B := by
  change _ ∧ n101010111110110T.valid _ _ (n10101011111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111110111T.valid _ _ (n10101011111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110110V,n101010111110111V⟩

def n1010101111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111010T n10101011111011T
theorem n1010101111101V : n1010101111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111101B := by
  change _ ∧ n10101011111010T.valid _ _ (n1010101111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111011T.valid _ _ (n1010101111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111010B := by funext i; fin_cases i <;> rfl
  have R : n1010101111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111010V,n10101011111011V⟩

def n101010111110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111100T n1010101111101T
theorem n101010111110V : n101010111110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111110B := by
  change _ ∧ n1010101111100T.valid _ _ (n101010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111101T.valid _ _ (n101010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111100B := by funext i; fin_cases i <;> rfl
  have R : n101010111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111100V,n1010101111101V⟩

def n101010111111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,1920),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111110000T n1010101111110001T
theorem n101010111111000V : n101010111111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111000B := by
  change _ ∧ n1010101111110000T.valid _ _ (n101010111111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111110001T.valid _ _ (n101010111111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111110000B := by funext i; fin_cases i <;> rfl
  have R : n101010111111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111110000V,n1010101111110001V⟩

def n10101011111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,1920),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111000T n101010111111001T
theorem n10101011111100V : n10101011111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111100B := by
  change _ ∧ n101010111111000T.valid _ _ (n10101011111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111001T.valid _ _ (n10101011111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111000B := by funext i; fin_cases i <;> rfl
  have R : n10101011111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111000V,n101010111111001V⟩

def n101010111111010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2816,2880)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111110100100T n1010101111110100101T
theorem n101010111111010010V : n101010111111010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111010010B := by
  change _ ∧ n1010101111110100100T.valid _ _ (n101010111111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111110100101T.valid _ _ (n101010111111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111110100100B := by funext i; fin_cases i <;> rfl
  have R : n101010111111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111110100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111110100100V,n1010101111110100101V⟩

def n10101011111101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1984,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111010010T n101010111111010011T
theorem n10101011111101001V : n10101011111101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111101001B := by
  change _ ∧ n101010111111010010T.valid _ _ (n10101011111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111010011T.valid _ _ (n10101011111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111010010B := by funext i; fin_cases i <;> rfl
  have R : n10101011111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111010010V,n101010111111010011V⟩

def n1010101111110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111101000T n10101011111101001T
theorem n1010101111110100V : n1010101111110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111110100B := by
  change _ ∧ n10101011111101000T.valid _ _ (n1010101111110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111101001T.valid _ _ (n1010101111110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111101000B := by funext i; fin_cases i <;> rfl
  have R : n1010101111110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111101000V,n10101011111101001V⟩

def n10101011111101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2880,2944),(1984,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111010110T n101010111111010111T
theorem n10101011111101011V : n10101011111101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111101011B := by
  change _ ∧ n101010111111010110T.valid _ _ (n10101011111101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111010111T.valid _ _ (n10101011111101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111010110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111010110V,n101010111111010111V⟩

def n1010101111110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2880,2944),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111110101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111101010T n10101011111101011T
theorem n1010101111110101V : n1010101111110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111110101B := by
  change _ ∧ n10101011111101010T.valid _ _ (n1010101111110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111101011T.valid _ _ (n1010101111110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111101010B := by funext i; fin_cases i <;> rfl
  have R : n1010101111110101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111101010V,n10101011111101011V⟩

def n101010111111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111110100T n1010101111110101T
theorem n101010111111010V : n101010111111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111010B := by
  change _ ∧ n1010101111110100T.valid _ _ (n101010111111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111110101T.valid _ _ (n101010111111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111110100B := by funext i; fin_cases i <;> rfl
  have R : n101010111111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111110100V,n1010101111110101V⟩

def n101010111111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111110110T n1010101111110111T
theorem n101010111111011V : n101010111111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111011B := by
  change _ ∧ n1010101111110110T.valid _ _ (n101010111111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111110111T.valid _ _ (n101010111111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111110110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111110110V,n1010101111110111V⟩

def n10101011111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1920,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111010T n101010111111011T
theorem n10101011111101V : n10101011111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111101B := by
  change _ ∧ n101010111111010T.valid _ _ (n10101011111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111011T.valid _ _ (n10101011111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111010B := by funext i; fin_cases i <;> rfl
  have R : n10101011111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111010V,n101010111111011V⟩

def n1010101111110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111100T n10101011111101T
theorem n1010101111110V : n1010101111110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111110B := by
  change _ ∧ n10101011111100T.valid _ _ (n1010101111110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111101T.valid _ _ (n1010101111110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111100B := by funext i; fin_cases i <;> rfl
  have R : n1010101111110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111100V,n10101011111101V⟩

def n1010101111111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3008),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111000T n10101011111111001T
theorem n1010101111111100V : n1010101111111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111100B := by
  change _ ∧ n10101011111111000T.valid _ _ (n1010101111111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111001T.valid _ _ (n1010101111111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111000B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111000V,n10101011111111001V⟩

def n1010101111111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111010T n10101011111111011T
theorem n1010101111111101V : n1010101111111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111101B := by
  change _ ∧ n10101011111111010T.valid _ _ (n1010101111111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111011T.valid _ _ (n1010101111111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111010B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111010V,n10101011111111011V⟩

def n101010111111110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111100T n1010101111111101T
theorem n101010111111110V : n101010111111110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111110B := by
  change _ ∧ n1010101111111100T.valid _ _ (n101010111111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111101T.valid _ _ (n101010111111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111100B := by funext i; fin_cases i <;> rfl
  have R : n101010111111110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111100V,n1010101111111101V⟩

def n1010101111111111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3068,3072),(2040,2048),(3064,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111111111111111110T n10101011111111111111111111111T
theorem n1010101111111111111111111111V : n1010101111111111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111111111111111111B := by
  change _ ∧ n10101011111111111111111111110T.valid _ _ (n1010101111111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111111111111111111T.valid _ _ (n1010101111111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111111111111111110V,n10101011111111111111111111111V⟩

def n101010111111111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2040,2048),(3064,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111111111111111110T n1010101111111111111111111111T
theorem n101010111111111111111111111V : n101010111111111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111111111111111111B := by
  change _ ∧ n1010101111111111111111111110T.valid _ _ (n101010111111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111111111111111111T.valid _ _ (n101010111111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111111111111111110V,n1010101111111111111111111111V⟩

def n10101011111111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2040,2048),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111111111111111110T n101010111111111111111111111T
theorem n10101011111111111111111111V : n10101011111111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111111111111111111B := by
  change _ ∧ n101010111111111111111111110T.valid _ _ (n10101011111111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111111111111111111T.valid _ _ (n10101011111111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111111111111111110V,n101010111111111111111111111V⟩

def n1010101111111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2032,2048),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111111111111110T n10101011111111111111111111T
theorem n1010101111111111111111111V : n1010101111111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111111111111111B := by
  change _ ∧ n10101011111111111111111110T.valid _ _ (n1010101111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111111111111111T.valid _ _ (n1010101111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111111111111110V,n10101011111111111111111111V⟩

def n101010111111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2032,2048),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111111111111110T n1010101111111111111111111T
theorem n101010111111111111111111V : n101010111111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111111111111111B := by
  change _ ∧ n1010101111111111111111110T.valid _ _ (n101010111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111111111111111T.valid _ _ (n101010111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111111111111110V,n1010101111111111111111111V⟩

def n10101011111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2032,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111111111111110T n101010111111111111111111T
theorem n10101011111111111111111V : n10101011111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111111111111111B := by
  change _ ∧ n101010111111111111111110T.valid _ _ (n10101011111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111111111111111T.valid _ _ (n10101011111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111111111111110V,n101010111111111111111111V⟩

def n1010101111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2016,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111111111110T n10101011111111111111111T
theorem n1010101111111111111111V : n1010101111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111111111111B := by
  change _ ∧ n10101011111111111111110T.valid _ _ (n1010101111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111111111111T.valid _ _ (n1010101111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111111111110V,n10101011111111111111111V⟩

def n101010111111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2016,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111111111110T n1010101111111111111111T
theorem n101010111111111111111V : n101010111111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111111111111B := by
  change _ ∧ n1010101111111111111110T.valid _ _ (n101010111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111111111111T.valid _ _ (n101010111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111111111110V,n1010101111111111111111V⟩

def n10101011111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2016,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111111111110T n101010111111111111111T
theorem n10101011111111111111V : n10101011111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111111111111B := by
  change _ ∧ n101010111111111111110T.valid _ _ (n10101011111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111111111111T.valid _ _ (n10101011111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111111111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111111111110V,n101010111111111111111V⟩

def n1010101111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(1984,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111111110T n10101011111111111111T
theorem n1010101111111111111V : n1010101111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111111111B := by
  change _ ∧ n10101011111111111110T.valid _ _ (n1010101111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111111111T.valid _ _ (n1010101111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111111110V,n10101011111111111111V⟩

def n101010111111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1984,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111111110T n1010101111111111111T
theorem n101010111111111111V : n101010111111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111111111B := by
  change _ ∧ n1010101111111111110T.valid _ _ (n101010111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111111111T.valid _ _ (n101010111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111111110V,n1010101111111111111V⟩

def n10101011111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1984,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111111110T n101010111111111111T
theorem n10101011111111111V : n10101011111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111111111B := by
  change _ ∧ n101010111111111110T.valid _ _ (n10101011111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111111111T.valid _ _ (n10101011111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111111110V,n101010111111111111V⟩

def n1010101111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1920,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111111110T n10101011111111111T
theorem n1010101111111111V : n1010101111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111111B := by
  change _ ∧ n10101011111111110T.valid _ _ (n1010101111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111111T.valid _ _ (n1010101111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111111110V,n10101011111111111V⟩

def n101010111111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111111110T n1010101111111111T
theorem n101010111111111V : n101010111111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111111B := by
  change _ ∧ n1010101111111110T.valid _ _ (n101010111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111111T.valid _ _ (n101010111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111111110V,n1010101111111111V⟩

def n10101011111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111111110T n101010111111111T
theorem n10101011111111V : n10101011111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111111B := by
  change _ ∧ n101010111111110T.valid _ _ (n10101011111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111111T.valid _ _ (n10101011111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111111110V,n101010111111111V⟩

def n1010101111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011111110T n10101011111111T
theorem n1010101111111V : n1010101111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111111B := by
  change _ ∧ n10101011111110T.valid _ _ (n1010101111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111111T.valid _ _ (n1010101111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011111110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011111110V,n10101011111111V⟩

def n101010111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101111110T n1010101111111T
theorem n101010111111V : n101010111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111111B := by
  change _ ∧ n1010101111110T.valid _ _ (n101010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111111T.valid _ _ (n101010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101111110B := by funext i; fin_cases i <;> rfl
  have R : n101010111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101111110V,n1010101111111V⟩

def n10101011111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010111110T n101010111111T
theorem n10101011111V : n10101011111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011111B := by
  change _ ∧ n101010111110T.valid _ _ (n10101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111111T.valid _ _ (n10101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010111110B := by funext i; fin_cases i <;> rfl
  have R : n10101011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010111110V,n101010111111V⟩

def n1010101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101011110T n10101011111T
theorem n1010101111V : n1010101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101111B := by
  change _ ∧ n10101011110T.valid _ _ (n1010101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011111T.valid _ _ (n1010101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101011110B := by funext i; fin_cases i <;> rfl
  have R : n1010101111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101011110V,n10101011111V⟩

def n101010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010101110T n1010101111T
theorem n101010111V : n101010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010111B := by
  change _ ∧ n1010101110T.valid _ _ (n101010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101111T.valid _ _ (n101010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010101110B := by funext i; fin_cases i <;> rfl
  have R : n101010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010101110V,n1010101111V⟩

def n10101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1536,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010110T n101010111T
theorem n10101011V : n10101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101011B := by
  change _ ∧ n101010110T.valid _ _ (n10101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101010111T.valid _ _ (n10101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010110B := by funext i; fin_cases i <;> rfl
  have R : n10101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010110V,n101010111V⟩

end HTTrees.Section8.CertJ2R1
