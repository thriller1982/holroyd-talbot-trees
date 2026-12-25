module

public import HTTrees.CertJ7R2Chunk1
public import HTTrees.CertJ7R2Chunk2
public import HTTrees.CertJ7R2Chunk3
public import HTTrees.CertJ7R2Chunk4
public import HTTrees.CertJ7R2Chunk5
public import HTTrees.CertJ7R2Chunk6
public import HTTrees.CertJ7R2Chunk7
public import HTTrees.CertJ7R2Chunk8
public import HTTrees.CertJ7R2Chunk9
public import HTTrees.CertJ7R2Chunk10
public import HTTrees.CertJ7R2Chunk11
public import HTTrees.CertJ7R2Chunk12
public import HTTrees.CertJ7R2Chunk13
public import HTTrees.CertJ7R2Chunk14
public import HTTrees.CertJ7R2Chunk15
public import HTTrees.CertJ7R2Chunk16
public import HTTrees.CertJ7R2Chunk17
public import HTTrees.CertJ7R2Chunk18
public import HTTrees.CertJ7R2Chunk19
public import HTTrees.CertJ7R2Chunk20
public import HTTrees.CertJ7R2Chunk21
public import HTTrees.CertJ7R2Chunk22
public import HTTrees.CertJ7R2Chunk23
public import HTTrees.CertJ7R2Chunk24
public import HTTrees.CertJ7R2Chunk25
public import HTTrees.CertJ7R2Chunk26
public import HTTrees.CertJ7R2Chunk27
public import HTTrees.CertJ7R2Chunk28
public import HTTrees.CertJ7R2Chunk29
public import HTTrees.CertJ7R2Chunk30
public import HTTrees.CertJ7R2Chunk31
public import HTTrees.CertJ7R2Chunk32
public import HTTrees.CertJ7R2Chunk33
public import HTTrees.CertJ7R2Chunk34
public import HTTrees.CertJ7R2Chunk35
public import HTTrees.CertJ7R2Chunk36
public import HTTrees.CertJ7R2Chunk37
public import HTTrees.CertJ7R2Chunk38
public import HTTrees.CertJ7R2Chunk39
public import HTTrees.CertJ7R2Chunk40
public import HTTrees.CertJ7R2Chunk41
public import HTTrees.CertJ7R2Chunk42

@[expose] public section

namespace HTTrees.Section8.CertJ7R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10001111111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(1792,2048),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10001111111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n100011111111111110T n100011111111111111T
theorem n10001111111111111V : n10001111111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10001111111111111B := by
  change _ ∧ n100011111111111110T.valid _ _ (n10001111111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n100011111111111111T.valid _ _ (n10001111111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10001111111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n100011111111111110B := by funext i; fin_cases i <;> rfl
  have R : n10001111111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n100011111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100011111111111110V,n100011111111111111V⟩

def n1000111111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1792,2048),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1000111111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10001111111111110T n10001111111111111T
theorem n1000111111111111V : n1000111111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1000111111111111B := by
  change _ ∧ n10001111111111110T.valid _ _ (n1000111111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10001111111111111T.valid _ _ (n1000111111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1000111111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10001111111111110B := by funext i; fin_cases i <;> rfl
  have R : n1000111111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10001111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10001111111111110V,n10001111111111111V⟩

def n100011111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1792,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100011111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1000111111111110T n1000111111111111T
theorem n100011111111111V : n100011111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100011111111111B := by
  change _ ∧ n1000111111111110T.valid _ _ (n100011111111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1000111111111111T.valid _ _ (n100011111111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100011111111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1000111111111110B := by funext i; fin_cases i <;> rfl
  have R : n100011111111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1000111111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000111111111110V,n1000111111111111V⟩

def n10001111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10001111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n100011111111110T n100011111111111T
theorem n10001111111111V : n10001111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10001111111111B := by
  change _ ∧ n100011111111110T.valid _ _ (n10001111111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n100011111111111T.valid _ _ (n10001111111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10001111111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n100011111111110B := by funext i; fin_cases i <;> rfl
  have R : n10001111111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n100011111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100011111111110V,n100011111111111V⟩

def n1000111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1000111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10001111111110T n10001111111111T
theorem n1000111111111V : n1000111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1000111111111B := by
  change _ ∧ n10001111111110T.valid _ _ (n1000111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10001111111111T.valid _ _ (n1000111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1000111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10001111111110B := by funext i; fin_cases i <;> rfl
  have R : n1000111111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10001111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10001111111110V,n10001111111111V⟩

def n100011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1000111111110T n1000111111111T
theorem n100011111111V : n100011111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100011111111B := by
  change _ ∧ n1000111111110T.valid _ _ (n100011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1000111111111T.valid _ _ (n100011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1000111111110B := by funext i; fin_cases i <;> rfl
  have R : n100011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1000111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000111111110V,n1000111111111V⟩

def n10001111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10001111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n100011111110T n100011111111T
theorem n10001111111V : n10001111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10001111111B := by
  change _ ∧ n100011111110T.valid _ _ (n10001111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n100011111111T.valid _ _ (n10001111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10001111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n100011111110B := by funext i; fin_cases i <;> rfl
  have R : n10001111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n100011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100011111110V,n100011111111V⟩

def n1000111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1000111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10001111110T n10001111111T
theorem n1000111111V : n1000111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1000111111B := by
  change _ ∧ n10001111110T.valid _ _ (n1000111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10001111111T.valid _ _ (n1000111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1000111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10001111110B := by funext i; fin_cases i <;> rfl
  have R : n1000111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10001111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10001111110V,n10001111111V⟩

def n100011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1000111110T n1000111111T
theorem n100011111V : n100011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100011111B := by
  change _ ∧ n1000111110T.valid _ _ (n100011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1000111111T.valid _ _ (n100011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1000111110B := by funext i; fin_cases i <;> rfl
  have R : n100011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1000111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000111110V,n1000111111V⟩

def n10001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n100011110T n100011111T
theorem n10001111V : n10001111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10001111B := by
  change _ ∧ n100011110T.valid _ _ (n10001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n100011111T.valid _ _ (n10001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n100011110B := by funext i; fin_cases i <;> rfl
  have R : n10001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n100011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100011110V,n100011111V⟩

def n1000111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1000111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10001110T n10001111T
theorem n1000111V : n1000111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1000111B := by
  change _ ∧ n10001110T.valid _ _ (n1000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10001111T.valid _ _ (n1000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10001110B := by funext i; fin_cases i <;> rfl
  have R : n1000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10001110V,n10001111V⟩

def n100011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1000110T n1000111T
theorem n100011V : n100011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100011B := by
  change _ ∧ n1000110T.valid _ _ (n100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1000111T.valid _ _ (n100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1000110B := by funext i; fin_cases i <;> rfl
  have R : n100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000110V,n1000111V⟩

def n10001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,2048),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n100010T n100011T
theorem n10001V : n10001T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10001B := by
  change _ ∧ n100010T.valid _ _ (n10001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n100011T.valid _ _ (n10001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n100010B := by funext i; fin_cases i <;> rfl
  have R : n10001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100010V,n100011V⟩

def n1000B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10000T n10001T
theorem n1000V : n1000T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1000B := by
  change _ ∧ n10000T.valid _ _ (n1000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10001T.valid _ _ (n1000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10000B := by funext i; fin_cases i <;> rfl
  have R : n1000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10000V,n10001V⟩

def n10011110111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(1792,2048),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011110111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n100111101110111010T n100111101110111011T
theorem n10011110111011101V : n10011110111011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011110111011101B := by
  change _ ∧ n100111101110111010T.valid _ _ (n10011110111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111101110111011T.valid _ _ (n10011110111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011110111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n100111101110111010B := by funext i; fin_cases i <;> rfl
  have R : n10011110111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n100111101110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111101110111010V,n100111101110111011V⟩

def n1001111011101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1792,2048),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111011101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10011110111011100T n10011110111011101T
theorem n1001111011101110V : n1001111011101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111011101110B := by
  change _ ∧ n10011110111011100T.valid _ _ (n1001111011101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011110111011101T.valid _ _ (n1001111011101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111011101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10011110111011100B := by funext i; fin_cases i <;> rfl
  have R : n1001111011101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10011110111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011110111011100V,n10011110111011101V⟩

def n100111101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1792,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1001111011101110T n1001111011101111T
theorem n100111101110111V : n100111101110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111101110111B := by
  change _ ∧ n1001111011101110T.valid _ _ (n100111101110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111011101111T.valid _ _ (n100111101110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111101110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1001111011101110B := by funext i; fin_cases i <;> rfl
  have R : n100111101110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1001111011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111011101110V,n1001111011101111V⟩

def n10011110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n100111101110110T n100111101110111T
theorem n10011110111011V : n10011110111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011110111011B := by
  change _ ∧ n100111101110110T.valid _ _ (n10011110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111101110111T.valid _ _ (n10011110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n100111101110110B := by funext i; fin_cases i <;> rfl
  have R : n10011110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n100111101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111101110110V,n100111101110111V⟩

def n1001111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10011110111010T n10011110111011T
theorem n1001111011101V : n1001111011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111011101B := by
  change _ ∧ n10011110111010T.valid _ _ (n1001111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011110111011T.valid _ _ (n1001111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10011110111010B := by funext i; fin_cases i <;> rfl
  have R : n1001111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10011110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011110111010V,n10011110111011V⟩

def n100111101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1001111011100T n1001111011101T
theorem n100111101110V : n100111101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111101110B := by
  change _ ∧ n1001111011100T.valid _ _ (n100111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111011101T.valid _ _ (n100111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1001111011100B := by funext i; fin_cases i <;> rfl
  have R : n100111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1001111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111011100V,n1001111011101V⟩

def n1001111011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10011110111110T n10011110111111T
theorem n1001111011111V : n1001111011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111011111B := by
  change _ ∧ n10011110111110T.valid _ _ (n1001111011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011110111111T.valid _ _ (n1001111011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10011110111110B := by funext i; fin_cases i <;> rfl
  have R : n1001111011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10011110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011110111110V,n10011110111111V⟩

def n100111101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1001111011110T n1001111011111T
theorem n100111101111V : n100111101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111101111B := by
  change _ ∧ n1001111011110T.valid _ _ (n100111101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111011111T.valid _ _ (n100111101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1001111011110B := by funext i; fin_cases i <;> rfl
  have R : n100111101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1001111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111011110V,n1001111011111V⟩

def n10011110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n100111101110T n100111101111T
theorem n10011110111V : n10011110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011110111B := by
  change _ ∧ n100111101110T.valid _ _ (n10011110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111101111T.valid _ _ (n10011110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n100111101110B := by funext i; fin_cases i <;> rfl
  have R : n10011110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n100111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111101110V,n100111101111V⟩

def n1001111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10011110110T n10011110111T
theorem n1001111011V : n1001111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111011B := by
  change _ ∧ n10011110110T.valid _ _ (n1001111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011110111T.valid _ _ (n1001111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10011110110B := by funext i; fin_cases i <;> rfl
  have R : n1001111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10011110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011110110V,n10011110111V⟩

def n100111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1001111010T n1001111011T
theorem n100111101V : n100111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111101B := by
  change _ ∧ n1001111010T.valid _ _ (n100111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111011T.valid _ _ (n100111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1001111010B := by funext i; fin_cases i <;> rfl
  have R : n100111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1001111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111010V,n1001111011V⟩

def n10011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n100111100T n100111101T
theorem n10011110V : n10011110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011110B := by
  change _ ∧ n100111100T.valid _ _ (n10011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111101T.valid _ _ (n10011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n100111100B := by funext i; fin_cases i <;> rfl
  have R : n10011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n100111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111100V,n100111101V⟩

def n100111111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1001111111100T n1001111111101T
theorem n100111111110V : n100111111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111111110B := by
  change _ ∧ n1001111111100T.valid _ _ (n100111111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111111101T.valid _ _ (n100111111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1001111111100B := by funext i; fin_cases i <;> rfl
  have R : n100111111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1001111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111111100V,n1001111111101V⟩

def n10011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n100111111110T n100111111111T
theorem n10011111111V : n10011111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011111111B := by
  change _ ∧ n100111111110T.valid _ _ (n10011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111111111T.valid _ _ (n10011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n100111111110B := by funext i; fin_cases i <;> rfl
  have R : n10011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n100111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111111110V,n100111111111V⟩

def n1001111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10011111110T n10011111111T
theorem n1001111111V : n1001111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111111B := by
  change _ ∧ n10011111110T.valid _ _ (n1001111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011111111T.valid _ _ (n1001111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10011111110B := by funext i; fin_cases i <;> rfl
  have R : n1001111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011111110V,n10011111111V⟩

def n100111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1001111110T n1001111111T
theorem n100111111V : n100111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111111B := by
  change _ ∧ n1001111110T.valid _ _ (n100111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111111T.valid _ _ (n100111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1001111110B := by funext i; fin_cases i <;> rfl
  have R : n100111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1001111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001111110V,n1001111111V⟩

def n10011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n100111110T n100111111T
theorem n10011111V : n10011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011111B := by
  change _ ∧ n100111110T.valid _ _ (n10011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111111T.valid _ _ (n10011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n100111110B := by funext i; fin_cases i <;> rfl
  have R : n10011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n100111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100111110V,n100111111V⟩

def n1001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(1024,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10011110T n10011111T
theorem n1001111V : n1001111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111B := by
  change _ ∧ n10011110T.valid _ _ (n1001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011111T.valid _ _ (n1001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10011110B := by funext i; fin_cases i <;> rfl
  have R : n1001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10011110V,n10011111V⟩

def n100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1001110T n1001111T
theorem n100111V : n100111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111B := by
  change _ ∧ n1001110T.valid _ _ (n100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001111T.valid _ _ (n100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1001110B := by funext i; fin_cases i <;> rfl
  have R : n100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1001110V,n1001111V⟩

def n10011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,2048),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n100110T n100111T
theorem n10011V : n10011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10011B := by
  change _ ∧ n100110T.valid _ _ (n10011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n100111T.valid _ _ (n10011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n100110B := by funext i; fin_cases i <;> rfl
  have R : n10011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100110V,n100111V⟩

def n1001B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10010T n10011T
theorem n1001V : n1001T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001B := by
  change _ ∧ n10010T.valid _ _ (n1001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10011T.valid _ _ (n1001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10010B := by funext i; fin_cases i <;> rfl
  have R : n1001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10010V,n10011V⟩

def n100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1000T n1001T
theorem n100V : n100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100B := by
  change _ ∧ n1000T.valid _ _ (n100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1001T.valid _ _ (n100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1000B := by funext i; fin_cases i <;> rfl
  have R : n100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1000V,n1001V⟩

def n1010110111010111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1920,2048),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111010111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110101111110T n10101101110101111111T
theorem n1010110111010111111V : n1010110111010111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111010111111B := by
  change _ ∧ n10101101110101111110T.valid _ _ (n1010110111010111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110101111111T.valid _ _ (n1010110111010111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111010111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110101111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111010111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110101111110V,n10101101110101111111V⟩

def n101011011101011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1920,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111010111110T n1010110111010111111T
theorem n101011011101011111V : n101011011101011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101011111B := by
  change _ ∧ n1010110111010111110T.valid _ _ (n101011011101011111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111010111111T.valid _ _ (n101011011101011111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101011111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111010111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101011111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111010111110V,n1010110111010111111V⟩

def n10101101110101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101011110T n101011011101011111T
theorem n10101101110101111V : n10101101110101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110101111B := by
  change _ ∧ n101011011101011110T.valid _ _ (n10101101110101111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101011111T.valid _ _ (n10101101110101111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110101111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101011110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110101111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101011110V,n101011011101011111V⟩

def n1010110111010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110101110T n10101101110101111T
theorem n1010110111010111V : n1010110111010111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111010111B := by
  change _ ∧ n10101101110101110T.valid _ _ (n1010110111010111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110101111T.valid _ _ (n1010110111010111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111010111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110101110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111010111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110101110V,n10101101110101111V⟩

def n101011011101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111010110T n1010110111010111T
theorem n101011011101011V : n101011011101011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101011B := by
  change _ ∧ n1010110111010110T.valid _ _ (n101011011101011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111010111T.valid _ _ (n101011011101011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111010110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111010110V,n1010110111010111V⟩

def n10101101110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011101010T n101011011101011T
theorem n10101101110101V : n10101101110101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110101B := by
  change _ ∧ n101011011101010T.valid _ _ (n10101101110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101011T.valid _ _ (n10101101110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011101010B := by funext i; fin_cases i <;> rfl
  have R : n10101101110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101010V,n101011011101011V⟩

def n1010110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101110100T n10101101110101T
theorem n1010110111010V : n1010110111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111010B := by
  change _ ∧ n10101101110100T.valid _ _ (n1010110111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110101T.valid _ _ (n1010110111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101110100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110100V,n10101101110101V⟩

def n101011011101110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(4032,4096),(1920,2048),(2048,2176),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010110111011101110110T n1010110111011101110111T
theorem n101011011101110111011V : n101011011101110111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101110111011B := by
  change _ ∧ n1010110111011101110110T.valid _ _ (n101011011101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101110111T.valid _ _ (n101011011101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010110111011101110110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011101110110V,n1010110111011101110111V⟩

def n10101101110111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2176),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011011101110111010T n101011011101110111011T
theorem n10101101110111011101V : n10101101110111011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111011101B := by
  change _ ∧ n101011011101110111010T.valid _ _ (n10101101110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101110111011T.valid _ _ (n10101101110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011011101110111010B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011011101110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110111010V,n101011011101110111011V⟩

def n1010110111011101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2176),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111011100T n10101101110111011101T
theorem n1010110111011101110V : n1010110111011101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011101110B := by
  change _ ∧ n10101101110111011100T.valid _ _ (n1010110111011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111011101T.valid _ _ (n1010110111011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111011100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111011100V,n10101101110111011101V⟩

def n101011011101110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(4032,4096),(1920,2048),(2176,2304),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010110111011101111110T n1010110111011101111111T
theorem n101011011101110111111V : n101011011101110111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101110111111B := by
  change _ ∧ n1010110111011101111110T.valid _ _ (n101011011101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101111111T.valid _ _ (n101011011101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010110111011101111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011101111110V,n1010110111011101111111V⟩

def n10101101110111011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2176,2304),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011011101110111110T n101011011101110111111T
theorem n10101101110111011111V : n10101101110111011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111011111B := by
  change _ ∧ n101011011101110111110T.valid _ _ (n10101101110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101110111111T.valid _ _ (n10101101110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011011101110111110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011011101110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110111110V,n101011011101110111111V⟩

def n1010110111011101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2176,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111011110T n10101101110111011111T
theorem n1010110111011101111V : n1010110111011101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011101111B := by
  change _ ∧ n10101101110111011110T.valid _ _ (n1010110111011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111011111T.valid _ _ (n1010110111011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111011110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111011110V,n10101101110111011111V⟩

def n101011011101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011101110T n1010110111011101111T
theorem n101011011101110111V : n101011011101110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101110111B := by
  change _ ∧ n1010110111011101110T.valid _ _ (n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101111T.valid _ _ (n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011101110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011101110V,n1010110111011101111V⟩

def n10101101110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101110110T n101011011101110111T
theorem n10101101110111011V : n10101101110111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111011B := by
  change _ ∧ n101011011101110110T.valid _ _ (n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101110111T.valid _ _ (n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101110110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110110V,n101011011101110111V⟩

def n1010110111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111010T n10101101110111011T
theorem n1010110111011101V : n1010110111011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011101B := by
  change _ ∧ n10101101110111010T.valid _ _ (n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111011T.valid _ _ (n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111010V,n10101101110111011V⟩

def n101011011101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111011100T n1010110111011101T
theorem n101011011101110V : n101011011101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101110B := by
  change _ ∧ n1010110111011100T.valid _ _ (n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101T.valid _ _ (n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111011100B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011100V,n1010110111011101V⟩

def n10101101110111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111000T n101011011101111001T
theorem n10101101110111100V : n10101101110111100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111100B := by
  change _ ∧ n101011011101111000T.valid _ _ (n10101101110111100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111001T.valid _ _ (n10101101110111100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111000B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111000V,n101011011101111001V⟩

def n10101101110111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111010T n101011011101111011T
theorem n10101101110111101V : n10101101110111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111101B := by
  change _ ∧ n101011011101111010T.valid _ _ (n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111011T.valid _ _ (n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111010B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111010V,n101011011101111011V⟩

def n1010110111011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111100T n10101101110111101T
theorem n1010110111011110V : n1010110111011110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011110B := by
  change _ ∧ n10101101110111100T.valid _ _ (n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111101T.valid _ _ (n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111100V,n10101101110111101V⟩

def n1010110111011111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2304,2432),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111110100T n10101101110111110101T
theorem n1010110111011111010V : n1010110111011111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111010B := by
  change _ ∧ n10101101110111110100T.valid _ _ (n1010110111011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111110101T.valid _ _ (n1010110111011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111110100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111110100V,n10101101110111110101V⟩

def n1010110111011111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111110110T n10101101110111110111T
theorem n1010110111011111011V : n1010110111011111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111011B := by
  change _ ∧ n10101101110111110110T.valid _ _ (n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111110111T.valid _ _ (n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111110110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111110110V,n10101101110111110111V⟩

def n101011011101111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111010T n1010110111011111011T
theorem n101011011101111101V : n101011011101111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101111101B := by
  change _ ∧ n1010110111011111010T.valid _ _ (n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111011T.valid _ _ (n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111010B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111010V,n1010110111011111011V⟩

def n10101101110111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111100T n101011011101111101T
theorem n10101101110111110V : n10101101110111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111110B := by
  change _ ∧ n101011011101111100T.valid _ _ (n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111101T.valid _ _ (n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111100B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111100V,n101011011101111101V⟩

def n1010110111011111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2304,2432),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111000T n10101101110111111001T
theorem n1010110111011111100V : n1010110111011111100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111100B := by
  change _ ∧ n10101101110111111000T.valid _ _ (n1010110111011111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111001T.valid _ _ (n1010110111011111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111000B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111000V,n10101101110111111001V⟩

def n1010110111011111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111010T n10101101110111111011T
theorem n1010110111011111101V : n1010110111011111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111101B := by
  change _ ∧ n10101101110111111010T.valid _ _ (n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111011T.valid _ _ (n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111010V,n10101101110111111011V⟩

def n101011011101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111100T n1010110111011111101T
theorem n101011011101111110V : n101011011101111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101111110B := by
  change _ ∧ n1010110111011111100T.valid _ _ (n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111101T.valid _ _ (n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111100B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111100V,n1010110111011111101V⟩

def n1010110111011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2432),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111100T n10101101110111111101T
theorem n1010110111011111110V : n1010110111011111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111110B := by
  change _ ∧ n10101101110111111100T.valid _ _ (n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111101T.valid _ _ (n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111100V,n10101101110111111101V⟩

def n101011011101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111110T n1010110111011111111T
theorem n101011011101111111V : n101011011101111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101111111B := by
  change _ ∧ n1010110111011111110T.valid _ _ (n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111111T.valid _ _ (n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111110V,n1010110111011111111V⟩

def n10101101110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111110T n101011011101111111T
theorem n10101101110111111V : n10101101110111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111111B := by
  change _ ∧ n101011011101111110T.valid _ _ (n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111111T.valid _ _ (n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111110V,n101011011101111111V⟩

def n1010110111011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111110T n10101101110111111T
theorem n1010110111011111V : n1010110111011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011111B := by
  change _ ∧ n10101101110111110T.valid _ _ (n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111T.valid _ _ (n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111110V,n10101101110111111V⟩

def n101011011101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111011110T n1010110111011111T
theorem n101011011101111V : n101011011101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101111B := by
  change _ ∧ n1010110111011110T.valid _ _ (n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111T.valid _ _ (n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111011110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011110V,n1010110111011111V⟩

def n10101101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011101110T n101011011101111T
theorem n10101101110111V : n10101101110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110111B := by
  change _ ∧ n101011011101110T.valid _ _ (n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111T.valid _ _ (n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011101110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110V,n101011011101111V⟩

def n1010110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101110110T n10101101110111T
theorem n1010110111011V : n1010110111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111011B := by
  change _ ∧ n10101101110110T.valid _ _ (n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111T.valid _ _ (n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101110110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110110V,n10101101110111V⟩

def n101011011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010110111010T n1010110111011T
theorem n101011011101V : n101011011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011101B := by
  change _ ∧ n1010110111010T.valid _ _ (n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011T.valid _ _ (n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010110111010B := by funext i; fin_cases i <;> rfl
  have R : n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111010V,n1010110111011V⟩

def n10101101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011011100T n101011011101T
theorem n10101101110V : n10101101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101110B := by
  change _ ∧ n101011011100T.valid _ _ (n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101T.valid _ _ (n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011011100B := by funext i; fin_cases i <;> rfl
  have R : n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011100V,n101011011101V⟩

def n10101101111101001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,2048),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111101001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111010010T n101011011111010011T
theorem n10101101111101001V : n10101101111101001T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111101001B := by
  change _ ∧ n101011011111010010T.valid _ _ (n10101101111101001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111010011T.valid _ _ (n10101101111101001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111101001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111010010B := by funext i; fin_cases i <;> rfl
  have R : n10101101111101001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111010010V,n101011011111010011V⟩

def n1010110111110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111101000T n10101101111101001T
theorem n1010110111110100V : n1010110111110100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110100B := by
  change _ ∧ n10101101111101000T.valid _ _ (n1010110111110100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101001T.valid _ _ (n1010110111110100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111101000B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111101000V,n10101101111101001V⟩

def n101011011111010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,1920),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111010110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111110101100T n1010110111110101101T
theorem n101011011111010110V : n101011011111010110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111010110B := by
  change _ ∧ n1010110111110101100T.valid _ _ (n101011011111010110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111110101101T.valid _ _ (n101011011111010110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111010110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111110101100B := by funext i; fin_cases i <;> rfl
  have R : n101011011111010110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111110101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110101100V,n1010110111110101101V⟩

def n1010110111110101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1920,2048),(2560,2688),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101111101011100T n10101101111101011101T
theorem n1010110111110101110V : n1010110111110101110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110101110B := by
  change _ ∧ n10101101111101011100T.valid _ _ (n1010110111110101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101011101T.valid _ _ (n1010110111110101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101111101011100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101111101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111101011100V,n10101101111101011101V⟩

def n101011011111010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1920,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111110101110T n1010110111110101111T
theorem n101011011111010111V : n101011011111010111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111010111B := by
  change _ ∧ n1010110111110101110T.valid _ _ (n101011011111010111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111110101111T.valid _ _ (n101011011111010111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111010111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111110101110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111010111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110101110V,n1010110111110101111V⟩

def n10101101111101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111010110T n101011011111010111T
theorem n10101101111101011V : n10101101111101011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111101011B := by
  change _ ∧ n101011011111010110T.valid _ _ (n10101101111101011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111010111T.valid _ _ (n10101101111101011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111101011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111010110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111101011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111010110V,n101011011111010111V⟩

def n1010110111110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111101010T n10101101111101011T
theorem n1010110111110101V : n1010110111110101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110101B := by
  change _ ∧ n10101101111101010T.valid _ _ (n1010110111110101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101011T.valid _ _ (n1010110111110101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111101010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111101010V,n10101101111101011V⟩

def n101011011111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111110100T n1010110111110101T
theorem n101011011111010V : n101011011111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111010B := by
  change _ ∧ n1010110111110100T.valid _ _ (n101011011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111110101T.valid _ _ (n101011011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111110100B := by funext i; fin_cases i <;> rfl
  have R : n101011011111010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110100V,n1010110111110101V⟩

def n1010110111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2816,3072),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111101100T n10101101111101101T
theorem n1010110111110110V : n1010110111110110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110110B := by
  change _ ∧ n10101101111101100T.valid _ _ (n1010110111110110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101101T.valid _ _ (n1010110111110110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111101100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111101100V,n10101101111101101V⟩

def n1010110111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2816,3072),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111101110T n10101101111101111T
theorem n1010110111110111V : n1010110111110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110111B := by
  change _ ∧ n10101101111101110T.valid _ _ (n1010110111110111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101111T.valid _ _ (n1010110111110111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111101110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111101110V,n10101101111101111V⟩

def n101011011111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111110110T n1010110111110111T
theorem n101011011111011V : n101011011111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111011B := by
  change _ ∧ n1010110111110110T.valid _ _ (n101011011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111110111T.valid _ _ (n101011011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111110110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110110V,n1010110111110111V⟩

def n10101101111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011111010T n101011011111011T
theorem n10101101111101V : n10101101111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111101B := by
  change _ ∧ n101011011111010T.valid _ _ (n10101101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111011T.valid _ _ (n10101101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011111010B := by funext i; fin_cases i <;> rfl
  have R : n10101101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111010V,n101011011111011V⟩

def n1010110111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101111100T n10101101111101T
theorem n1010110111110V : n1010110111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111110B := by
  change _ ∧ n10101101111100T.valid _ _ (n1010110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111101T.valid _ _ (n1010110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101111100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111100V,n10101101111101V⟩

def n1010110111111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111111000T n10101101111111001T
theorem n1010110111111100V : n1010110111111100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111111100B := by
  change _ ∧ n10101101111111000T.valid _ _ (n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111001T.valid _ _ (n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111111000B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111000V,n10101101111111001V⟩

def n101011011111110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,1920),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111111101000T n1010110111111101001T
theorem n101011011111110100V : n101011011111110100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111110100B := by
  change _ ∧ n1010110111111101000T.valid _ _ (n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101001T.valid _ _ (n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111111101000B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111101000V,n1010110111111101001V⟩

def n10101101111111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111110100T n101011011111110101T
theorem n10101101111111010V : n10101101111111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111111010B := by
  change _ ∧ n101011011111110100T.valid _ _ (n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111110101T.valid _ _ (n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111110100B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110100V,n101011011111110101V⟩

def n1010110111111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111111010T n10101101111111011T
theorem n1010110111111101V : n1010110111111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111111101B := by
  change _ ∧ n10101101111111010T.valid _ _ (n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111011T.valid _ _ (n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111010V,n10101101111111011V⟩

def n101011011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111111100T n1010110111111101T
theorem n101011011111110V : n101011011111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111110B := by
  change _ ∧ n1010110111111100T.valid _ _ (n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101T.valid _ _ (n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111111100B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111100V,n1010110111111101V⟩

def n101011011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111111110T n1010110111111111T
theorem n101011011111111V : n101011011111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111111B := by
  change _ ∧ n1010110111111110T.valid _ _ (n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111111T.valid _ _ (n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111110V,n1010110111111111V⟩

def n10101101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011111110T n101011011111111T
theorem n10101101111111V : n10101101111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111111B := by
  change _ ∧ n101011011111110T.valid _ _ (n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111111T.valid _ _ (n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011111110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110V,n101011011111111V⟩

def n1010110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101111110T n10101101111111T
theorem n1010110111111V : n1010110111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111111B := by
  change _ ∧ n10101101111110T.valid _ _ (n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111T.valid _ _ (n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111110V,n10101101111111V⟩

def n101011011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010110111110T n1010110111111T
theorem n101011011111V : n101011011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011111B := by
  change _ ∧ n1010110111110T.valid _ _ (n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111T.valid _ _ (n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010110111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110V,n1010110111111V⟩

def n10101101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011011110T n101011011111T
theorem n10101101111V : n10101101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101111B := by
  change _ ∧ n101011011110T.valid _ _ (n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111T.valid _ _ (n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011011110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011110V,n101011011111V⟩

def n1010110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10101101110T n10101101111T
theorem n1010110111V : n1010110111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110111B := by
  change _ ∧ n10101101110T.valid _ _ (n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111T.valid _ _ (n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10101101110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110V,n10101101111V⟩

def n101011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010110110T n1010110111T
theorem n101011011V : n101011011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011011B := by
  change _ ∧ n1010110110T.valid _ _ (n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111T.valid _ _ (n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010110110B := by funext i; fin_cases i <;> rfl
  have R : n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110110V,n1010110111V⟩

def n10101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011010T n101011011T
theorem n10101101V : n10101101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101101B := by
  change _ ∧ n101011010T.valid _ _ (n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011T.valid _ _ (n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011010B := by funext i; fin_cases i <;> rfl
  have R : n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011010V,n101011011V⟩

def n1010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101100T n10101101T
theorem n1010110V : n1010110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010110B := by
  change _ ∧ n10101100T.valid _ _ (n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101T.valid _ _ (n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101100B := by funext i; fin_cases i <;> rfl
  have R : n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101100V,n10101101V⟩

def n1010111111010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(3072,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101111110101010T n10101111110101011T
theorem n1010111111010101V : n1010111111010101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111111010101B := by
  change _ ∧ n10101111110101010T.valid _ _ (n1010111111010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111110101011T.valid _ _ (n1010111111010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101111110101010B := by funext i; fin_cases i <;> rfl
  have R : n1010111111010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101111110101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110101010V,n10101111110101011V⟩

def n101011111101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(3072,3328),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010111111010100T n1010111111010101T
theorem n101011111101010V : n101011111101010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011111101010B := by
  change _ ∧ n1010111111010100T.valid _ _ (n101011111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111010101T.valid _ _ (n101011111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010111111010100B := by funext i; fin_cases i <;> rfl
  have R : n101011111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010111111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111010100V,n1010111111010101V⟩

def n10101111110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011111101010T n101011111101011T
theorem n10101111110101V : n10101111110101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101111110101B := by
  change _ ∧ n101011111101010T.valid _ _ (n10101111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111101011T.valid _ _ (n10101111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011111101010B := by funext i; fin_cases i <;> rfl
  have R : n10101111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111101010V,n101011111101011V⟩

def n1010111111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101111110100T n10101111110101T
theorem n1010111111010V : n1010111111010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111111010B := by
  change _ ∧ n10101111110100T.valid _ _ (n1010111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111110101T.valid _ _ (n1010111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101111110100B := by funext i; fin_cases i <;> rfl
  have R : n1010111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110100V,n10101111110101V⟩

def n1010111111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101111110110T n10101111110111T
theorem n1010111111011V : n1010111111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111111011B := by
  change _ ∧ n10101111110110T.valid _ _ (n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111110111T.valid _ _ (n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101111110110B := by funext i; fin_cases i <;> rfl
  have R : n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110110V,n10101111110111V⟩

def n101011111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010111111010T n1010111111011T
theorem n101011111101V : n101011111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011111101B := by
  change _ ∧ n1010111111010T.valid _ _ (n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111011T.valid _ _ (n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010111111010B := by funext i; fin_cases i <;> rfl
  have R : n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111010V,n1010111111011V⟩

def n10101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011111100T n101011111101T
theorem n10101111110V : n10101111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101111110B := by
  change _ ∧ n101011111100T.valid _ _ (n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111101T.valid _ _ (n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011111100B := by funext i; fin_cases i <;> rfl
  have R : n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111100V,n101011111101V⟩

def n1010111111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101111111100T n10101111111101T
theorem n1010111111110V : n1010111111110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111111110B := by
  change _ ∧ n10101111111100T.valid _ _ (n1010111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111111101T.valid _ _ (n1010111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101111111100B := by funext i; fin_cases i <;> rfl
  have R : n1010111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111111100V,n10101111111101V⟩

def n101011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010111111110T n1010111111111T
theorem n101011111111V : n101011111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011111111B := by
  change _ ∧ n1010111111110T.valid _ _ (n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111111T.valid _ _ (n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010111111110B := by funext i; fin_cases i <;> rfl
  have R : n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111110V,n1010111111111V⟩

def n10101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011111110T n101011111111T
theorem n10101111111V : n10101111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101111111B := by
  change _ ∧ n101011111110T.valid _ _ (n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111111T.valid _ _ (n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011111110B := by funext i; fin_cases i <;> rfl
  have R : n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111110V,n101011111111V⟩

def n1010111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10101111110T n10101111111T
theorem n1010111111V : n1010111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111111B := by
  change _ ∧ n10101111110T.valid _ _ (n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111111T.valid _ _ (n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10101111110B := by funext i; fin_cases i <;> rfl
  have R : n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110V,n10101111111V⟩

def n101011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010111110T n1010111111T
theorem n101011111V : n101011111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011111B := by
  change _ ∧ n1010111110T.valid _ _ (n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111T.valid _ _ (n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010111110B := by funext i; fin_cases i <;> rfl
  have R : n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111110V,n1010111111V⟩

def n10101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011110T n101011111T
theorem n10101111V : n10101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101111B := by
  change _ ∧ n101011110T.valid _ _ (n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111T.valid _ _ (n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011110B := by funext i; fin_cases i <;> rfl
  have R : n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110V,n101011111V⟩

def n1010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101110T n10101111T
theorem n1010111V : n1010111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010111B := by
  change _ ∧ n10101110T.valid _ _ (n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111T.valid _ _ (n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101110B := by funext i; fin_cases i <;> rfl
  have R : n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101110V,n10101111V⟩

def n101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110T n1010111T
theorem n101011V : n101011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101011B := by
  change _ ∧ n1010110T.valid _ _ (n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111T.valid _ _ (n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110B := by funext i; fin_cases i <;> rfl
  have R : n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110V,n1010111V⟩

def n10101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101010T n101011T
theorem n10101V : n10101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10101B := by
  change _ ∧ n101010T.valid _ _ (n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011T.valid _ _ (n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101010B := by funext i; fin_cases i <;> rfl
  have R : n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010V,n101011V⟩

def n1010B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10100T n10101T
theorem n1010V : n1010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1010B := by
  change _ ∧ n10100T.valid _ _ (n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101T.valid _ _ (n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10100B := by funext i; fin_cases i <;> rfl
  have R : n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10100V,n10101V⟩

def n101111001100011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1920,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011000110110T n1011110011000110111T
theorem n101111001100011011V : n101111001100011011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101111001100011011B := by
  change _ ∧ n1011110011000110110T.valid _ _ (n101111001100011011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011000110111T.valid _ _ (n101111001100011011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100011011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011000110110B := by funext i; fin_cases i <;> rfl
  have R : n101111001100011011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011000110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011000110110V,n1011110011000110111V⟩

def n10111100110001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001100011010T n101111001100011011T
theorem n10111100110001101V : n10111100110001101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10111100110001101B := by
  change _ ∧ n101111001100011010T.valid _ _ (n10111100110001101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100011011T.valid _ _ (n10111100110001101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110001101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001100011010B := by funext i; fin_cases i <;> rfl
  have R : n10111100110001101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001100011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100011010V,n101111001100011011V⟩

def n1011110011000110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011000110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100110001100T n10111100110001101T
theorem n1011110011000110V : n1011110011000110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1011110011000110B := by
  change _ ∧ n10111100110001100T.valid _ _ (n1011110011000110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110001101T.valid _ _ (n1011110011000110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011000110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100110001100B := by funext i; fin_cases i <;> rfl
  have R : n1011110011000110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100110001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110001100V,n10111100110001101V⟩

def n1011110011000111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2304,2560),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011000111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100110001110T n10111100110001111T
theorem n1011110011000111V : n1011110011000111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1011110011000111B := by
  change _ ∧ n10111100110001110T.valid _ _ (n1011110011000111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110001111T.valid _ _ (n1011110011000111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011000111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100110001110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011000111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110001110V,n10111100110001111V⟩

def n101111001100011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1011110011000110T n1011110011000111T
theorem n101111001100011V : n101111001100011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101111001100011B := by
  change _ ∧ n1011110011000110T.valid _ _ (n101111001100011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011000111T.valid _ _ (n101111001100011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1011110011000110B := by funext i; fin_cases i <;> rfl
  have R : n101111001100011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1011110011000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011000110V,n1011110011000111V⟩

def n10111100110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1792,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101111001100010T n101111001100011T
theorem n10111100110001V : n10111100110001T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10111100110001B := by
  change _ ∧ n101111001100010T.valid _ _ (n10111100110001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100011T.valid _ _ (n10111100110001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101111001100010B := by funext i; fin_cases i <;> rfl
  have R : n10111100110001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101111001100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100010V,n101111001100011V⟩

def n1011110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111100110000T n10111100110001T
theorem n1011110011000V : n1011110011000T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1011110011000B := by
  change _ ∧ n10111100110000T.valid _ _ (n1011110011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110001T.valid _ _ (n1011110011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111100110000B := by funext i; fin_cases i <;> rfl
  have R : n1011110011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111100110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110000V,n10111100110001V⟩

def n101111001100110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(4032,4096),(1920,2048),(2048,2176),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1011110011001100110010T n1011110011001100110011T
theorem n101111001100110011001V : n101111001100110011001T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n101111001100110011001B := by
  change _ ∧ n1011110011001100110010T.valid _ _ (n101111001100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001100110011T.valid _ _ (n101111001100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1011110011001100110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1011110011001100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001100110010V,n1011110011001100110011V⟩

def n10111100110011001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2176),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111001100110011000T n101111001100110011001T
theorem n10111100110011001100V : n10111100110011001100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10111100110011001100B := by
  change _ ∧ n101111001100110011000T.valid _ _ (n10111100110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100110011001T.valid _ _ (n10111100110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111001100110011000B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111001100110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100110011000V,n101111001100110011001V⟩

def n1011110011001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2176),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10111100110011001100T n10111100110011001101T
theorem n1011110011001100110V : n1011110011001100110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1011110011001100110B := by
  change _ ∧ n10111100110011001100T.valid _ _ (n1011110011001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011001101T.valid _ _ (n1011110011001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10111100110011001100B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10111100110011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011001100V,n10111100110011001101V⟩

def n10111100110011001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2176,2304),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111001100110011100T n101111001100110011101T
theorem n10111100110011001110V : n10111100110011001110T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10111100110011001110B := by
  change _ ∧ n101111001100110011100T.valid _ _ (n10111100110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100110011101T.valid _ _ (n10111100110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111001100110011100B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111001100110011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100110011100V,n101111001100110011101V⟩

def n1011110011001100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2176,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10111100110011001110T n10111100110011001111T
theorem n1011110011001100111V : n1011110011001100111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1011110011001100111B := by
  change _ ∧ n10111100110011001110T.valid _ _ (n1011110011001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011001111T.valid _ _ (n1011110011001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10111100110011001110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10111100110011001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011001110V,n10111100110011001111V⟩

end HTTrees.Section8.CertJ7R2
