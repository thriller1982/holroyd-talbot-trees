module

public import HTTrees.CertJ5R6Chunk1
public import HTTrees.CertJ5R6Chunk2
public import HTTrees.CertJ5R6Chunk3
public import HTTrees.CertJ5R6Chunk4
public import HTTrees.CertJ5R6Chunk5
public import HTTrees.CertJ5R6Chunk6
public import HTTrees.CertJ5R6Chunk7
public import HTTrees.CertJ5R6Chunk8
public import HTTrees.CertJ5R6Chunk9
public import HTTrees.CertJ5R6Chunk10
public import HTTrees.CertJ5R6Chunk11
public import HTTrees.CertJ5R6Chunk12
public import HTTrees.CertJ5R6Chunk13
public import HTTrees.CertJ5R6Chunk14
public import HTTrees.CertJ5R6Chunk15
public import HTTrees.CertJ5R6Chunk16
public import HTTrees.CertJ5R6Chunk17
public import HTTrees.CertJ5R6Chunk18
public import HTTrees.CertJ5R6Chunk19
public import HTTrees.CertJ5R6Chunk20
public import HTTrees.CertJ5R6Chunk21
public import HTTrees.CertJ5R6Chunk22
public import HTTrees.CertJ5R6Chunk23
public import HTTrees.CertJ5R6Chunk24
public import HTTrees.CertJ5R6Chunk25
public import HTTrees.CertJ5R6Chunk26
public import HTTrees.CertJ5R6Chunk27
public import HTTrees.CertJ5R6Chunk28
public import HTTrees.CertJ5R6Chunk29
public import HTTrees.CertJ5R6Chunk30
public import HTTrees.CertJ5R6Chunk31
public import HTTrees.CertJ5R6Chunk32
public import HTTrees.CertJ5R6Chunk33

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110111111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(2016,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101111111110T n101101111111111T
theorem n10110111111111V : n10110111111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111111B := by
  change _ ∧ n101101111111110T.valid _ _ (n10110111111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111111T.valid _ _ (n10110111111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101111111110B := by funext i; fin_cases i <;> rfl
  have R : n10110111111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111111110V,n101101111111111V⟩

def n1011011111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110111111110T n10110111111111T
theorem n1011011111111V : n1011011111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111111B := by
  change _ ∧ n10110111111110T.valid _ _ (n1011011111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111111T.valid _ _ (n1011011111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110111111110B := by funext i; fin_cases i <;> rfl
  have R : n1011011111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111111110V,n10110111111111V⟩

def n101101111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111110T n1011011111111T
theorem n101101111111V : n101101111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111111B := by
  change _ ∧ n1011011111110T.valid _ _ (n101101111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111111T.valid _ _ (n101101111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111110B := by funext i; fin_cases i <;> rfl
  have R : n101101111111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111110V,n1011011111111V⟩

def n10110111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101111110T n101101111111T
theorem n10110111111V : n10110111111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111111B := by
  change _ ∧ n101101111110T.valid _ _ (n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111111T.valid _ _ (n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101111110B := by funext i; fin_cases i <;> rfl
  have R : n10110111111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101111110V,n101101111111V⟩

def n1011011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110111110T n10110111111T
theorem n1011011111V : n1011011111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111B := by
  change _ ∧ n10110111110T.valid _ _ (n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111111T.valid _ _ (n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110111110B := by funext i; fin_cases i <;> rfl
  have R : n1011011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110111110V,n10110111111V⟩

def n101101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011110T n1011011111T
theorem n101101111V : n101101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111B := by
  change _ ∧ n1011011110T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111T.valid _ _ (n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011110B := by funext i; fin_cases i <;> rfl
  have R : n101101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011110V,n1011011111V⟩

def n10110111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101110T n101101111T
theorem n10110111V : n10110111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110111B := by
  change _ ∧ n101101110T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101111T.valid _ _ (n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101110B := by funext i; fin_cases i <;> rfl
  have R : n10110111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101110V,n101101111V⟩

def n1011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110110T n10110111T
theorem n1011011V : n1011011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011B := by
  change _ ∧ n10110110T.valid _ _ (n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111T.valid _ _ (n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110V,n10110111V⟩

def n101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010T n1011011T
theorem n101101V : n101101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101B := by
  change _ ∧ n1011010T.valid _ _ (n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011T.valid _ _ (n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010B := by funext i; fin_cases i <;> rfl
  have R : n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010V,n1011011V⟩

def n10110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101100T n101101T
theorem n10110V : n10110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10110B := by
  change _ ∧ n101100T.valid _ _ (n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101T.valid _ _ (n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101100B := by funext i; fin_cases i <;> rfl
  have R : n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101100V,n101101V⟩

def n10111011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110110T n101110111T
theorem n10111011V : n10111011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111011B := by
  change _ ∧ n101110110T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110111T.valid _ _ (n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110110B := by funext i; fin_cases i <;> rfl
  have R : n10111011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110110V,n101110111V⟩

def n1011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111010T n10111011T
theorem n1011101V : n1011101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011101B := by
  change _ ∧ n10111010T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111010B := by funext i; fin_cases i <;> rfl
  have R : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010V,n10111011V⟩

def n101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011100T n1011101T
theorem n101110V : n101110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101110B := by
  change _ ∧ n1011100T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011100B := by funext i; fin_cases i <;> rfl
  have R : n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100V,n1011101V⟩

def n1011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111100T n10111101T
theorem n1011110V : n1011110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011110B := by
  change _ ∧ n10111100T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111101T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111100B := by funext i; fin_cases i <;> rfl
  have R : n1011110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100V,n10111101V⟩

def n101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011110T n1011111T
theorem n101111V : n101111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101111B := by
  change _ ∧ n1011110T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011110B := by funext i; fin_cases i <;> rfl
  have R : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110V,n1011111V⟩

def n10111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110T n101111T
theorem n10111V : n10111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10111B := by
  change _ ∧ n101110T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110B := by funext i; fin_cases i <;> rfl
  have R : n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110V,n101111V⟩

def n1011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110T n10111T
theorem n1011V : n1011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011B := by
  change _ ∧ n10110T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110B := by funext i; fin_cases i <;> rfl
  have R : n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110V,n10111V⟩

def n101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1010T n1011T
theorem n101V : n101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101B := by
  change _ ∧ n1010T.valid _ _ (n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011T.valid _ _ (n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1010B := by funext i; fin_cases i <;> rfl
  have R : n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010V,n1011V⟩

def n10B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n100T n101T
theorem n10V : n10T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n10B := by
  change _ ∧ n100T.valid _ _ (n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101T.valid _ _ (n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n100B := by funext i; fin_cases i <;> rfl
  have R : n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100V,n101V⟩

def n111000101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110001010100T n1110001010101T
theorem n111000101010V : n111000101010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010B := by
  change _ ∧ n1110001010100T.valid _ _ (n111000101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010101T.valid _ _ (n111000101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110001010100B := by funext i; fin_cases i <;> rfl
  have R : n111000101010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100V,n1110001010101V⟩

def n11100010101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000101010T n111000101011T
theorem n11100010101V : n11100010101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101B := by
  change _ ∧ n111000101010T.valid _ _ (n11100010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101011T.valid _ _ (n11100010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000101010B := by funext i; fin_cases i <;> rfl
  have R : n11100010101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111000101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010V,n111000101011V⟩

def n1110001010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010100T n11100010101T
theorem n1110001010V : n1110001010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010B := by
  change _ ∧ n11100010100T.valid _ _ (n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101T.valid _ _ (n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100V,n11100010101V⟩

def n111000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001010T n1110001011T
theorem n111000101V : n111000101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101B := by
  change _ ∧ n1110001010T.valid _ _ (n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001011T.valid _ _ (n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010V,n1110001011V⟩

def n11100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000100T n111000101T
theorem n11100010V : n11100010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010B := by
  change _ ∧ n111000100T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101T.valid _ _ (n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100V,n111000101V⟩

def n1110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010T n11100011T
theorem n1110001V : n1110001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001B := by
  change _ ∧ n11100010T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100011T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010V,n11100011V⟩

def n111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110000T n1110001T
theorem n111000V : n111000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000B := by
  change _ ∧ n1110000T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110000B := by funext i; fin_cases i <;> rfl
  have R : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000V,n1110001V⟩

def n11100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000T n111001T
theorem n11100V : n11100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100B := by
  change _ ∧ n111000T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111001T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000B := by funext i; fin_cases i <;> rfl
  have R : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000V,n111001V⟩

def n1110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

def n1B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10T n11T
theorem n1V : n1T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1B := by
  change _ ∧ n10T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10B := by funext i; fin_cases i <;> rfl
  have R : n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10V,n11V⟩

def nRootB : GridBox (Fin System.j5.ncut) := fun i => (#[(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def nRootT : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n0T n1T
theorem nRootV : nRootT.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) nRootB := by
  change _ ∧ n0T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n0B := by funext i; fin_cases i <;> rfl
  have R : nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n0V,n1V⟩

theorem verified : nRootT.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) (unitGrid System.j5) := by
  have E : unitGrid System.j5 = nRootB := by funext i; fin_cases i <;> rfl
  rw [E]
  exact nRootV

#print axioms verified

end HTTrees.Section8.CertJ5R6
