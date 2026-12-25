module

public import HTTrees.CertJ7R3Chunk1
public import HTTrees.CertJ7R3Chunk2
public import HTTrees.CertJ7R3Chunk3
public import HTTrees.CertJ7R3Chunk4
public import HTTrees.CertJ7R3Chunk5
public import HTTrees.CertJ7R3Chunk6
public import HTTrees.CertJ7R3Chunk7
public import HTTrees.CertJ7R3Chunk8
public import HTTrees.CertJ7R3Chunk9
public import HTTrees.CertJ7R3Chunk10
public import HTTrees.CertJ7R3Chunk11
public import HTTrees.CertJ7R3Chunk12
public import HTTrees.CertJ7R3Chunk13
public import HTTrees.CertJ7R3Chunk14
public import HTTrees.CertJ7R3Chunk15
public import HTTrees.CertJ7R3Chunk16
public import HTTrees.CertJ7R3Chunk17
public import HTTrees.CertJ7R3Chunk18
public import HTTrees.CertJ7R3Chunk19
public import HTTrees.CertJ7R3Chunk20
public import HTTrees.CertJ7R3Chunk21
public import HTTrees.CertJ7R3Chunk22
public import HTTrees.CertJ7R3Chunk23
public import HTTrees.CertJ7R3Chunk24
public import HTTrees.CertJ7R3Chunk25
public import HTTrees.CertJ7R3Chunk26
public import HTTrees.CertJ7R3Chunk27
public import HTTrees.CertJ7R3Chunk28
public import HTTrees.CertJ7R3Chunk29
public import HTTrees.CertJ7R3Chunk30
public import HTTrees.CertJ7R3Chunk31

@[expose] public section

namespace HTTrees.Section8.CertJ7R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101011011101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011101110T n1010110111011101111T
theorem n101011011101110111V : n101011011101110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101110111B := by
  change _ ∧ n1010110111011101110T.valid _ _ (n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101111T.valid _ _ (n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011101110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011101110V,n1010110111011101111V⟩

def n10101101110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101110110T n101011011101110111T
theorem n10101101110111011V : n10101101110111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111011B := by
  change _ ∧ n101011011101110110T.valid _ _ (n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101110111T.valid _ _ (n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101110110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110110V,n101011011101110111V⟩

def n1010110111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111010T n10101101110111011T
theorem n1010110111011101V : n1010110111011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011101B := by
  change _ ∧ n10101101110111010T.valid _ _ (n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111011T.valid _ _ (n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111010V,n10101101110111011V⟩

def n101011011101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111011100T n1010110111011101T
theorem n101011011101110V : n101011011101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101110B := by
  change _ ∧ n1010110111011100T.valid _ _ (n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011101T.valid _ _ (n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111011100B := by funext i; fin_cases i <;> rfl
  have R : n101011011101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011100V,n1010110111011101V⟩

def n10101101110111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111010T n101011011101111011T
theorem n10101101110111101V : n10101101110111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111101B := by
  change _ ∧ n101011011101111010T.valid _ _ (n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111011T.valid _ _ (n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111010B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111010V,n101011011101111011V⟩

def n1010110111011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111100T n10101101110111101T
theorem n1010110111011110V : n1010110111011110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011110B := by
  change _ ∧ n10101101110111100T.valid _ _ (n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111101T.valid _ _ (n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111100V,n10101101110111101V⟩

def n1010110111011111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111110110T n10101101110111110111T
theorem n1010110111011111011V : n1010110111011111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011111011B := by
  change _ ∧ n10101101110111110110T.valid _ _ (n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111110111T.valid _ _ (n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111110110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111011B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111110110V,n10101101110111110111V⟩

def n101011011101111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111010T n1010110111011111011T
theorem n101011011101111101V : n101011011101111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101111101B := by
  change _ ∧ n1010110111011111010T.valid _ _ (n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111011T.valid _ _ (n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111010B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111010V,n1010110111011111011V⟩

def n10101101110111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111100T n101011011101111101T
theorem n10101101110111110V : n10101101110111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111110B := by
  change _ ∧ n101011011101111100T.valid _ _ (n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111101T.valid _ _ (n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111100B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111100V,n101011011101111101V⟩

def n1010110111011111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111010T n10101101110111111011T
theorem n1010110111011111101V : n1010110111011111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011111101B := by
  change _ ∧ n10101101110111111010T.valid _ _ (n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111011T.valid _ _ (n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111010V,n10101101110111111011V⟩

def n101011011101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111100T n1010110111011111101T
theorem n101011011101111110V : n101011011101111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101111110B := by
  change _ ∧ n1010110111011111100T.valid _ _ (n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111101T.valid _ _ (n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111100B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111100V,n1010110111011111101V⟩

def n10101101110111111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2432),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011011101111111010T n101011011101111111011T
theorem n10101101110111111101V : n10101101110111111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111111101B := by
  change _ ∧ n101011011101111111010T.valid _ _ (n10101101110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111111011T.valid _ _ (n10101101110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011011101111111010B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011011101111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111111010V,n101011011101111111011V⟩

def n1010110111011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2432),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111100T n10101101110111111101T
theorem n1010110111011111110V : n1010110111011111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011111110B := by
  change _ ∧ n10101101110111111100T.valid _ _ (n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111101T.valid _ _ (n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111100V,n10101101110111111101V⟩

def n1010110111011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101110111111110T n10101101110111111111T
theorem n1010110111011111111V : n1010110111011111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011111111B := by
  change _ ∧ n10101101110111111110T.valid _ _ (n1010110111011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111111T.valid _ _ (n1010110111011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101110111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111111110V,n10101101110111111111V⟩

def n101011011101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111011111110T n1010110111011111111T
theorem n101011011101111111V : n101011011101111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101111111B := by
  change _ ∧ n1010110111011111110T.valid _ _ (n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111111T.valid _ _ (n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111011111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011111110V,n1010110111011111111V⟩

def n10101101110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011101111110T n101011011101111111T
theorem n10101101110111111V : n10101101110111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111111B := by
  change _ ∧ n101011011101111110T.valid _ _ (n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111111T.valid _ _ (n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011101111110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101111110V,n101011011101111111V⟩

def n1010110111011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101110111110T n10101101110111111T
theorem n1010110111011111V : n1010110111011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011111B := by
  change _ ∧ n10101101110111110T.valid _ _ (n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111111T.valid _ _ (n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101110111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110111110V,n10101101110111111V⟩

def n101011011101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111011110T n1010110111011111T
theorem n101011011101111V : n101011011101111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101111B := by
  change _ ∧ n1010110111011110T.valid _ _ (n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011111T.valid _ _ (n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111011110B := by funext i; fin_cases i <;> rfl
  have R : n101011011101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111011110V,n1010110111011111V⟩

def n10101101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011101110T n101011011101111T
theorem n10101101110111V : n10101101110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110111B := by
  change _ ∧ n101011011101110T.valid _ _ (n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101111T.valid _ _ (n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011101110B := by funext i; fin_cases i <;> rfl
  have R : n10101101110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011101110V,n101011011101111V⟩

def n1010110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101110110T n10101101110111T
theorem n1010110111011V : n1010110111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111011B := by
  change _ ∧ n10101101110110T.valid _ _ (n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101110111T.valid _ _ (n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101110110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110110V,n10101101110111V⟩

def n101011011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010110111010T n1010110111011T
theorem n101011011101V : n101011011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011101B := by
  change _ ∧ n1010110111010T.valid _ _ (n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111011T.valid _ _ (n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010110111010B := by funext i; fin_cases i <;> rfl
  have R : n101011011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111010V,n1010110111011V⟩

def n10101101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011011100T n101011011101T
theorem n10101101110V : n10101101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101110B := by
  change _ ∧ n101011011100T.valid _ _ (n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011101T.valid _ _ (n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011011100B := by funext i; fin_cases i <;> rfl
  have R : n10101101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011100V,n101011011101V⟩

def n10101101111111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111110000T n101011011111110001T
theorem n10101101111111000V : n10101101111111000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111111000B := by
  change _ ∧ n101011011111110000T.valid _ _ (n10101101111111000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111110001T.valid _ _ (n10101101111111000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111110000B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110000V,n101011011111110001V⟩

def n1010110111111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111111000T n10101101111111001T
theorem n1010110111111100V : n1010110111111100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111100B := by
  change _ ∧ n10101101111111000T.valid _ _ (n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111001T.valid _ _ (n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111111000B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111000V,n10101101111111001V⟩

def n101011011111110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,1920),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111111101000T n1010110111111101001T
theorem n101011011111110100V : n101011011111110100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111110100B := by
  change _ ∧ n1010110111111101000T.valid _ _ (n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101001T.valid _ _ (n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111111101000B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111101000V,n1010110111111101001V⟩

def n1010110111111101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2560,2688),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101111111010100T n10101101111111010101T
theorem n1010110111111101010V : n1010110111111101010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111101010B := by
  change _ ∧ n10101101111111010100T.valid _ _ (n1010110111111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111010101T.valid _ _ (n1010110111111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101111111010100B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111101010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101111111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111010100V,n10101101111111010101V⟩

def n101011011111110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111111101010T n1010110111111101011T
theorem n101011011111110101V : n101011011111110101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111110101B := by
  change _ ∧ n1010110111111101010T.valid _ _ (n101011011111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101011T.valid _ _ (n101011011111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111111101010B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111101010V,n1010110111111101011V⟩

def n10101101111111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111110100T n101011011111110101T
theorem n10101101111111010V : n10101101111111010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111111010B := by
  change _ ∧ n101011011111110100T.valid _ _ (n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111110101T.valid _ _ (n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111110100B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110100V,n101011011111110101V⟩

def n1010110111111101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2560,2688),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101101111111011000T n10101101111111011001T
theorem n1010110111111101100V : n1010110111111101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111101100B := by
  change _ ∧ n10101101111111011000T.valid _ _ (n1010110111111101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111011001T.valid _ _ (n1010110111111101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101101111111011000B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101111111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111011000V,n10101101111111011001V⟩

def n101011011111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111111101100T n1010110111111101101T
theorem n101011011111110110V : n101011011111110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111110110B := by
  change _ ∧ n1010110111111101100T.valid _ _ (n101011011111110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101101T.valid _ _ (n101011011111110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111111101100B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111101100V,n1010110111111101101V⟩

def n101011011111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110111111101110T n1010110111111101111T
theorem n101011011111110111V : n101011011111110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111110111B := by
  change _ ∧ n1010110111111101110T.valid _ _ (n101011011111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101111T.valid _ _ (n101011011111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110111111101110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111101110V,n1010110111111101111V⟩

def n10101101111111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111110110T n101011011111110111T
theorem n10101101111111011V : n10101101111111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111111011B := by
  change _ ∧ n101011011111110110T.valid _ _ (n10101101111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111110111T.valid _ _ (n10101101111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111110110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110110V,n101011011111110111V⟩

def n1010110111111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111111010T n10101101111111011T
theorem n1010110111111101V : n1010110111111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111101B := by
  change _ ∧ n10101101111111010T.valid _ _ (n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111011T.valid _ _ (n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111111010B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111010V,n10101101111111011V⟩

def n101011011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111111100T n1010110111111101T
theorem n101011011111110V : n101011011111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111110B := by
  change _ ∧ n1010110111111100T.valid _ _ (n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111101T.valid _ _ (n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111111100B := by funext i; fin_cases i <;> rfl
  have R : n101011011111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111100V,n1010110111111101V⟩

def n10101101111111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2816,3072),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101011011111111100T n101011011111111101T
theorem n10101101111111110V : n10101101111111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111111110B := by
  change _ ∧ n101011011111111100T.valid _ _ (n10101101111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111111101T.valid _ _ (n10101101111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101011011111111100B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011011111111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111111100V,n101011011111111101V⟩

def n1010110111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2816,3072),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10101101111111110T n10101101111111111T
theorem n1010110111111111V : n1010110111111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111111B := by
  change _ ∧ n10101101111111110T.valid _ _ (n1010110111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111111T.valid _ _ (n1010110111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10101101111111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101101111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111111110V,n10101101111111111V⟩

def n101011011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010110111111110T n1010110111111111T
theorem n101011011111111V : n101011011111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111111B := by
  change _ ∧ n1010110111111110T.valid _ _ (n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111111T.valid _ _ (n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010110111111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010110111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111111110V,n1010110111111111V⟩

def n10101101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011011111110T n101011011111111T
theorem n10101101111111V : n10101101111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111111B := by
  change _ ∧ n101011011111110T.valid _ _ (n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111111T.valid _ _ (n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011011111110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011111110V,n101011011111111V⟩

def n1010110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101101111110T n10101101111111T
theorem n1010110111111V : n1010110111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111111B := by
  change _ ∧ n10101101111110T.valid _ _ (n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111111T.valid _ _ (n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101101111110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101111110V,n10101101111111V⟩

def n101011011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010110111110T n1010110111111T
theorem n101011011111V : n101011011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011111B := by
  change _ ∧ n1010110111110T.valid _ _ (n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111111T.valid _ _ (n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010110111110B := by funext i; fin_cases i <;> rfl
  have R : n101011011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110111110V,n1010110111111V⟩

def n10101101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011011110T n101011011111T
theorem n10101101111V : n10101101111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111B := by
  change _ ∧ n101011011110T.valid _ _ (n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011111T.valid _ _ (n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011011110B := by funext i; fin_cases i <;> rfl
  have R : n10101101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011011110V,n101011011111V⟩

def n1010110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10101101110T n10101101111T
theorem n1010110111V : n1010110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111B := by
  change _ ∧ n10101101110T.valid _ _ (n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101111T.valid _ _ (n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10101101110B := by funext i; fin_cases i <;> rfl
  have R : n1010110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101101110V,n10101101111V⟩

def n101011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010110110T n1010110111T
theorem n101011011V : n101011011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011B := by
  change _ ∧ n1010110110T.valid _ _ (n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010110111T.valid _ _ (n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010110110B := by funext i; fin_cases i <;> rfl
  have R : n101011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110110V,n1010110111V⟩

def n10101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011010T n101011011T
theorem n10101101V : n10101101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101B := by
  change _ ∧ n101011010T.valid _ _ (n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011011T.valid _ _ (n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011010B := by funext i; fin_cases i <;> rfl
  have R : n10101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011010V,n101011011V⟩

def n1010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101100T n10101101T
theorem n1010110V : n1010110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110B := by
  change _ ∧ n10101100T.valid _ _ (n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101101T.valid _ _ (n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101100B := by funext i; fin_cases i <;> rfl
  have R : n1010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101100V,n10101101V⟩

def n101011111101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(3072,3328),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010111111011100T n1010111111011101T
theorem n101011111101110V : n101011111101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011111101110B := by
  change _ ∧ n1010111111011100T.valid _ _ (n101011111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111011101T.valid _ _ (n101011111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010111111011100B := by funext i; fin_cases i <;> rfl
  have R : n101011111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1010111111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111011100V,n1010111111011101V⟩

def n10101111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101011111101110T n101011111101111T
theorem n10101111110111V : n10101111110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101111110111B := by
  change _ ∧ n101011111101110T.valid _ _ (n10101111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111101111T.valid _ _ (n10101111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101011111101110B := by funext i; fin_cases i <;> rfl
  have R : n10101111110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101011111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111101110V,n101011111101111V⟩

def n1010111111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10101111110110T n10101111110111T
theorem n1010111111011V : n1010111111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010111111011B := by
  change _ ∧ n10101111110110T.valid _ _ (n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111110111T.valid _ _ (n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10101111110110B := by funext i; fin_cases i <;> rfl
  have R : n1010111111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10101111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110110V,n10101111110111V⟩

def n101011111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010111111010T n1010111111011T
theorem n101011111101V : n101011111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011111101B := by
  change _ ∧ n1010111111010T.valid _ _ (n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111011T.valid _ _ (n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010111111010B := by funext i; fin_cases i <;> rfl
  have R : n101011111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111010V,n1010111111011V⟩

def n10101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011111100T n101011111101T
theorem n10101111110V : n10101111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101111110B := by
  change _ ∧ n101011111100T.valid _ _ (n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111101T.valid _ _ (n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011111100B := by funext i; fin_cases i <;> rfl
  have R : n10101111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111100V,n101011111101V⟩

def n101011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1010111111110T n1010111111111T
theorem n101011111111V : n101011111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011111111B := by
  change _ ∧ n1010111111110T.valid _ _ (n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111111T.valid _ _ (n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1010111111110B := by funext i; fin_cases i <;> rfl
  have R : n101011111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1010111111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111111110V,n1010111111111V⟩

def n10101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101011111110T n101011111111T
theorem n10101111111V : n10101111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101111111B := by
  change _ ∧ n101011111110T.valid _ _ (n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111111T.valid _ _ (n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101011111110B := by funext i; fin_cases i <;> rfl
  have R : n10101111111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011111110V,n101011111111V⟩

def n1010111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10101111110T n10101111111T
theorem n1010111111V : n1010111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010111111B := by
  change _ ∧ n10101111110T.valid _ _ (n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111111T.valid _ _ (n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10101111110B := by funext i; fin_cases i <;> rfl
  have R : n1010111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111110V,n10101111111V⟩

def n101011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1010111110T n1010111111T
theorem n101011111V : n101011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011111B := by
  change _ ∧ n1010111110T.valid _ _ (n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111111T.valid _ _ (n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1010111110B := by funext i; fin_cases i <;> rfl
  have R : n101011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111110V,n1010111111V⟩

def n10101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101011110T n101011111T
theorem n10101111V : n10101111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101111B := by
  change _ ∧ n101011110T.valid _ _ (n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011111T.valid _ _ (n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101011110B := by funext i; fin_cases i <;> rfl
  have R : n10101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110V,n101011111V⟩

def n1010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10101110T n10101111T
theorem n1010111V : n1010111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010111B := by
  change _ ∧ n10101110T.valid _ _ (n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101111T.valid _ _ (n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10101110B := by funext i; fin_cases i <;> rfl
  have R : n1010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101110V,n10101111V⟩

def n101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1010110T n1010111T
theorem n101011V : n101011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011B := by
  change _ ∧ n1010110T.valid _ _ (n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1010111T.valid _ _ (n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1010110B := by funext i; fin_cases i <;> rfl
  have R : n101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110V,n1010111V⟩

def n10101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101010T n101011T
theorem n10101V : n10101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101B := by
  change _ ∧ n101010T.valid _ _ (n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101011T.valid _ _ (n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101010B := by funext i; fin_cases i <;> rfl
  have R : n10101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010V,n101011V⟩

def n1010B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10100T n10101T
theorem n1010V : n1010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010B := by
  change _ ∧ n10100T.valid _ _ (n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10101T.valid _ _ (n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10100B := by funext i; fin_cases i <;> rfl
  have R : n1010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10100V,n10101V⟩

def n101111001100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011001100110T n1011110011001100111T
theorem n101111001100110011V : n101111001100110011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100110011B := by
  change _ ∧ n1011110011001100110T.valid _ _ (n101111001100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001100111T.valid _ _ (n101111001100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011001100110B := by funext i; fin_cases i <;> rfl
  have R : n101111001100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001100110V,n1011110011001100111V⟩

def n10111100110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001100110010T n101111001100110011T
theorem n10111100110011001V : n10111100110011001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011001B := by
  change _ ∧ n101111001100110010T.valid _ _ (n10111100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100110011T.valid _ _ (n10111100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001100110010B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100110010V,n101111001100110011V⟩

def n1011110011001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100110011000T n10111100110011001T
theorem n1011110011001100V : n1011110011001100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011001100B := by
  change _ ∧ n10111100110011000T.valid _ _ (n1011110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011001T.valid _ _ (n1011110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100110011000B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011000V,n10111100110011001V⟩

def n101111001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1011110011001100T n1011110011001101T
theorem n101111001100110V : n101111001100110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100110B := by
  change _ ∧ n1011110011001100T.valid _ _ (n101111001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001101T.valid _ _ (n101111001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1011110011001100B := by funext i; fin_cases i <;> rfl
  have R : n101111001100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1011110011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001100V,n1011110011001101V⟩

def n101111001100111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1920,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011001110010T n1011110011001110011T
theorem n101111001100111001V : n101111001100111001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100111001B := by
  change _ ∧ n1011110011001110010T.valid _ _ (n101111001100111001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001110011T.valid _ _ (n101111001100111001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100111001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011001110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001100111001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011001110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001110010V,n1011110011001110011V⟩

def n10111100110011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001100111000T n101111001100111001T
theorem n10111100110011100V : n10111100110011100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011100B := by
  change _ ∧ n101111001100111000T.valid _ _ (n10111100110011100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100111001T.valid _ _ (n10111100110011100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001100111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001100111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100111000V,n101111001100111001V⟩

def n101111001100111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,1920),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011001110100T n1011110011001110101T
theorem n101111001100111010V : n101111001100111010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100111010B := by
  change _ ∧ n1011110011001110100T.valid _ _ (n101111001100111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001110101T.valid _ _ (n101111001100111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011001110100B := by funext i; fin_cases i <;> rfl
  have R : n101111001100111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011001110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001110100V,n1011110011001110101V⟩

def n10111100110011101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2432),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111001100111011000T n101111001100111011001T
theorem n10111100110011101100V : n10111100110011101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011101100B := by
  change _ ∧ n101111001100111011000T.valid _ _ (n10111100110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100111011001T.valid _ _ (n10111100110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111001100111011000B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111001100111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100111011000V,n101111001100111011001V⟩

def n1011110011001110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2432),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10111100110011101100T n10111100110011101101T
theorem n1011110011001110110V : n1011110011001110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011001110110B := by
  change _ ∧ n10111100110011101100T.valid _ _ (n1011110011001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011101101T.valid _ _ (n1011110011001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10111100110011101100B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10111100110011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011101100V,n10111100110011101101V⟩

def n101111001100111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1920,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011001110110T n1011110011001110111T
theorem n101111001100111011V : n101111001100111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100111011B := by
  change _ ∧ n1011110011001110110T.valid _ _ (n101111001100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001110111T.valid _ _ (n101111001100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011001110110B := by funext i; fin_cases i <;> rfl
  have R : n101111001100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011001110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001110110V,n1011110011001110111V⟩

def n10111100110011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001100111010T n101111001100111011T
theorem n10111100110011101V : n10111100110011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011101B := by
  change _ ∧ n101111001100111010T.valid _ _ (n10111100110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100111011T.valid _ _ (n10111100110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001100111010B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001100111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100111010V,n101111001100111011V⟩

def n1011110011001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100110011100T n10111100110011101T
theorem n1011110011001110V : n1011110011001110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011001110B := by
  change _ ∧ n10111100110011100T.valid _ _ (n1011110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011101T.valid _ _ (n1011110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100110011100B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100110011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011100V,n10111100110011101V⟩

def n1011110011001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100110011110T n10111100110011111T
theorem n1011110011001111V : n1011110011001111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011001111B := by
  change _ ∧ n10111100110011110T.valid _ _ (n1011110011001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011111T.valid _ _ (n1011110011001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100110011110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110011110V,n10111100110011111V⟩

def n101111001100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1011110011001110T n1011110011001111T
theorem n101111001100111V : n101111001100111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100111B := by
  change _ ∧ n1011110011001110T.valid _ _ (n101111001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001111T.valid _ _ (n101111001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1011110011001110B := by funext i; fin_cases i <;> rfl
  have R : n101111001100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1011110011001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011001110V,n1011110011001111V⟩

def n10111100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101111001100110T n101111001100111T
theorem n10111100110011V : n10111100110011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110011B := by
  change _ ∧ n101111001100110T.valid _ _ (n10111100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001100111T.valid _ _ (n10111100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101111001100110B := by funext i; fin_cases i <;> rfl
  have R : n10111100110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101111001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100110V,n101111001100111V⟩

def n1011110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111100110010T n10111100110011T
theorem n1011110011001V : n1011110011001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011001B := by
  change _ ∧ n10111100110010T.valid _ _ (n1011110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110011T.valid _ _ (n1011110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111100110010B := by funext i; fin_cases i <;> rfl
  have R : n1011110011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110010V,n10111100110011V⟩

def n101111001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110011000T n1011110011001T
theorem n101111001100V : n101111001100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001100B := by
  change _ ∧ n1011110011000T.valid _ _ (n101111001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011001T.valid _ _ (n101111001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110011000B := by funext i; fin_cases i <;> rfl
  have R : n101111001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011000V,n1011110011001V⟩

def n10111100110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101111001101110T n101111001101111T
theorem n10111100110111V : n10111100110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110111B := by
  change _ ∧ n101111001101110T.valid _ _ (n10111100110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001101111T.valid _ _ (n10111100110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101111001101110B := by funext i; fin_cases i <;> rfl
  have R : n10111100110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101111001101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001101110V,n101111001101111V⟩

def n1011110011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111100110110T n10111100110111T
theorem n1011110011011V : n1011110011011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011011B := by
  change _ ∧ n10111100110110T.valid _ _ (n1011110011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100110111T.valid _ _ (n1011110011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111100110110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110110V,n10111100110111V⟩

def n101111001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110011010T n1011110011011T
theorem n101111001101V : n101111001101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001101B := by
  change _ ∧ n1011110011010T.valid _ _ (n101111001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011011T.valid _ _ (n101111001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110011010B := by funext i; fin_cases i <;> rfl
  have R : n101111001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011010V,n1011110011011V⟩

def n10111100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111001100T n101111001101T
theorem n10111100110V : n10111100110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100110B := by
  change _ ∧ n101111001100T.valid _ _ (n10111100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001101T.valid _ _ (n10111100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111001100B := by funext i; fin_cases i <;> rfl
  have R : n10111100110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001100V,n101111001101V⟩

def n101111001110110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,1920),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001110110000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110011101100000T n1011110011101100001T
theorem n101111001110110000V : n101111001110110000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001110110000B := by
  change _ ∧ n1011110011101100000T.valid _ _ (n101111001110110000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011101100001T.valid _ _ (n101111001110110000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001110110000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110011101100000B := by funext i; fin_cases i <;> rfl
  have R : n101111001110110000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011110011101100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011101100000V,n1011110011101100001V⟩

def n10111100111011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(1792,2048),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100111011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001110110000T n101111001110110001T
theorem n10111100111011000V : n10111100111011000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100111011000B := by
  change _ ∧ n101111001110110000T.valid _ _ (n10111100111011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001110110001T.valid _ _ (n10111100111011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100111011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001110110000B := by funext i; fin_cases i <;> rfl
  have R : n10111100111011000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001110110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001110110000V,n101111001110110001V⟩

def n10111100111011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(1792,2048),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100111011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101111001110110010T n101111001110110011T
theorem n10111100111011001V : n10111100111011001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100111011001B := by
  change _ ∧ n101111001110110010T.valid _ _ (n10111100111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001110110011T.valid _ _ (n10111100111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101111001110110010B := by funext i; fin_cases i <;> rfl
  have R : n10111100111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111001110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001110110010V,n101111001110110011V⟩

def n1011110011101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10111100111011000T n10111100111011001T
theorem n1011110011101100V : n1011110011101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011101100B := by
  change _ ∧ n10111100111011000T.valid _ _ (n1011110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100111011001T.valid _ _ (n1011110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10111100111011000B := by funext i; fin_cases i <;> rfl
  have R : n1011110011101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111100111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100111011000V,n10111100111011001V⟩

def n101111001110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,2816),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1011110011101100T n1011110011101101T
theorem n101111001110110V : n101111001110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001110110B := by
  change _ ∧ n1011110011101100T.valid _ _ (n101111001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011101101T.valid _ _ (n101111001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1011110011101100B := by funext i; fin_cases i <;> rfl
  have R : n101111001110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1011110011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011101100V,n1011110011101101V⟩

def n10111100111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n101111001110110T n101111001110111T
theorem n10111100111011V : n10111100111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100111011B := by
  change _ ∧ n101111001110110T.valid _ _ (n10111100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001110111T.valid _ _ (n10111100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n101111001110110B := by funext i; fin_cases i <;> rfl
  have R : n10111100111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101111001110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001110110V,n101111001110111V⟩

def n1011110011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111100111010T n10111100111011T
theorem n1011110011101V : n1011110011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011101B := by
  change _ ∧ n10111100111010T.valid _ _ (n1011110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100111011T.valid _ _ (n1011110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111100111010B := by funext i; fin_cases i <;> rfl
  have R : n1011110011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111100111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100111010V,n10111100111011V⟩

def n101111001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110011100T n1011110011101T
theorem n101111001110V : n101111001110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001110B := by
  change _ ∧ n1011110011100T.valid _ _ (n101111001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011101T.valid _ _ (n101111001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110011100B := by funext i; fin_cases i <;> rfl
  have R : n101111001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011100V,n1011110011101V⟩

def n1011110011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111100111110T n10111100111111T
theorem n1011110011111V : n1011110011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011111B := by
  change _ ∧ n10111100111110T.valid _ _ (n1011110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100111111T.valid _ _ (n1011110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111100111110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111100111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100111110V,n10111100111111V⟩

def n101111001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110011110T n1011110011111T
theorem n101111001111V : n101111001111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001111B := by
  change _ ∧ n1011110011110T.valid _ _ (n101111001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011111T.valid _ _ (n101111001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110011110B := by funext i; fin_cases i <;> rfl
  have R : n101111001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110011110V,n1011110011111V⟩

def n10111100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111001110T n101111001111T
theorem n10111100111V : n10111100111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100111B := by
  change _ ∧ n101111001110T.valid _ _ (n10111100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001111T.valid _ _ (n10111100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111001110B := by funext i; fin_cases i <;> rfl
  have R : n10111100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111001110V,n101111001111V⟩

def n1011110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10111100110T n10111100111T
theorem n1011110011V : n1011110011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110011B := by
  change _ ∧ n10111100110T.valid _ _ (n1011110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111100111T.valid _ _ (n1011110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10111100110B := by funext i; fin_cases i <;> rfl
  have R : n1011110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10111100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100110V,n10111100111V⟩

def n101111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1011110010T n1011110011T
theorem n101111001V : n101111001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111001B := by
  change _ ∧ n1011110010T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110011T.valid _ _ (n101111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1011110010B := by funext i; fin_cases i <;> rfl
  have R : n101111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1011110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110010V,n1011110011V⟩

def n10111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111000T n101111001T
theorem n10111100V : n10111100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111100B := by
  change _ ∧ n101111000T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111001T.valid _ _ (n10111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111000B := by funext i; fin_cases i <;> rfl
  have R : n10111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111000V,n101111001V⟩

def n1011110111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111101110010T n10111101110011T
theorem n1011110111001V : n1011110111001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110111001B := by
  change _ ∧ n10111101110010T.valid _ _ (n1011110111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111101110011T.valid _ _ (n1011110111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111101110010B := by funext i; fin_cases i <;> rfl
  have R : n1011110111001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101110010V,n10111101110011V⟩

def n101111011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110111000T n1011110111001T
theorem n101111011100V : n101111011100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111011100B := by
  change _ ∧ n1011110111000T.valid _ _ (n101111011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110111001T.valid _ _ (n101111011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110111000B := by funext i; fin_cases i <;> rfl
  have R : n101111011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110111000V,n1011110111001V⟩

def n101111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110111010T n1011110111011T
theorem n101111011101V : n101111011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111011101B := by
  change _ ∧ n1011110111010T.valid _ _ (n101111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110111011T.valid _ _ (n101111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110111010B := by funext i; fin_cases i <;> rfl
  have R : n101111011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110111010V,n1011110111011V⟩

def n10111101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,2560),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111011100T n101111011101T
theorem n10111101110V : n10111101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111101110B := by
  change _ ∧ n101111011100T.valid _ _ (n10111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111011101T.valid _ _ (n10111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111011100B := by funext i; fin_cases i <;> rfl
  have R : n10111101110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111011100V,n101111011101V⟩

def n101111011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110111100T n1011110111101T
theorem n101111011110V : n101111011110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111011110B := by
  change _ ∧ n1011110111100T.valid _ _ (n101111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110111101T.valid _ _ (n101111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110111100B := by funext i; fin_cases i <;> rfl
  have R : n101111011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110111100V,n1011110111101V⟩

def n101111011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011110111110T n1011110111111T
theorem n101111011111V : n101111011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111011111B := by
  change _ ∧ n1011110111110T.valid _ _ (n101111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110111111T.valid _ _ (n101111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011110111110B := by funext i; fin_cases i <;> rfl
  have R : n101111011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110111110V,n1011110111111V⟩

def n10111101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111011110T n101111011111T
theorem n10111101111V : n10111101111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111101111B := by
  change _ ∧ n101111011110T.valid _ _ (n10111101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111011111T.valid _ _ (n10111101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111011110B := by funext i; fin_cases i <;> rfl
  have R : n10111101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111011110V,n101111011111V⟩

def n1011110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10111101110T n10111101111T
theorem n1011110111V : n1011110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110111B := by
  change _ ∧ n10111101110T.valid _ _ (n1011110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111101111T.valid _ _ (n1011110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10111101110B := by funext i; fin_cases i <;> rfl
  have R : n1011110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101110V,n10111101111V⟩

def n101111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1011110110T n1011110111T
theorem n101111011V : n101111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111011B := by
  change _ ∧ n1011110110T.valid _ _ (n101111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011110111T.valid _ _ (n101111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1011110110B := by funext i; fin_cases i <;> rfl
  have R : n101111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1011110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110110V,n1011110111V⟩

def n10111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111010T n101111011T
theorem n10111101V : n10111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111101B := by
  change _ ∧ n101111010T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111011T.valid _ _ (n10111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111010B := by funext i; fin_cases i <;> rfl
  have R : n10111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010V,n101111011V⟩

def n1011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10111100T n10111101T
theorem n1011110V : n1011110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110B := by
  change _ ∧ n10111100T.valid _ _ (n1011110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111101T.valid _ _ (n1011110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10111100B := by funext i; fin_cases i <;> rfl
  have R : n1011110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100V,n10111101V⟩

def n1011111011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10111110110010T n10111110110011T
theorem n1011111011001V : n1011111011001T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011111011001B := by
  change _ ∧ n10111110110010T.valid _ _ (n1011111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111110110011T.valid _ _ (n1011111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10111110110010B := by funext i; fin_cases i <;> rfl
  have R : n1011111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n10111110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110110010V,n10111110110011V⟩

def n101111101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011111011000T n1011111011001T
theorem n101111101100V : n101111101100T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111101100B := by
  change _ ∧ n1011111011000T.valid _ _ (n101111101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111011001T.valid _ _ (n101111101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011111011000B := by funext i; fin_cases i <;> rfl
  have R : n101111101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111011000V,n1011111011001V⟩

def n101111101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011111011010T n1011111011011T
theorem n101111101101V : n101111101101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111101101B := by
  change _ ∧ n1011111011010T.valid _ _ (n101111101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111011011T.valid _ _ (n101111101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011111011010B := by funext i; fin_cases i <;> rfl
  have R : n101111101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111011010V,n1011111011011V⟩

def n10111110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,3584),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111101100T n101111101101T
theorem n10111110110V : n10111110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111110110B := by
  change _ ∧ n101111101100T.valid _ _ (n10111110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111101101T.valid _ _ (n10111110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111101100B := by funext i; fin_cases i <;> rfl
  have R : n10111110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111101100V,n101111101101V⟩

def n101111101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1011111011100T n1011111011101T
theorem n101111101110V : n101111101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111101110B := by
  change _ ∧ n1011111011100T.valid _ _ (n101111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111011101T.valid _ _ (n101111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1011111011100B := by funext i; fin_cases i <;> rfl
  have R : n101111101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1011111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111011100V,n1011111011101V⟩

def n10111110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n101111101110T n101111101111T
theorem n10111110111V : n10111110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111110111B := by
  change _ ∧ n101111101110T.valid _ _ (n10111110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111101111T.valid _ _ (n10111110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n101111101110B := by funext i; fin_cases i <;> rfl
  have R : n10111110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n101111101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111101110V,n101111101111V⟩

def n1011111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n10111110110T n10111110111T
theorem n1011111011V : n1011111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011111011B := by
  change _ ∧ n10111110110T.valid _ _ (n1011111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111110111T.valid _ _ (n1011111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n10111110110B := by funext i; fin_cases i <;> rfl
  have R : n1011111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n10111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110110V,n10111110111V⟩

def n101111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1011111010T n1011111011T
theorem n101111101V : n101111101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111101B := by
  change _ ∧ n1011111010T.valid _ _ (n101111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111011T.valid _ _ (n101111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1011111010B := by funext i; fin_cases i <;> rfl
  have R : n101111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1011111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111010V,n1011111011V⟩

def n10111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111100T n101111101T
theorem n10111110V : n10111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111110B := by
  change _ ∧ n101111100T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111101T.valid _ _ (n10111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111100B := by funext i; fin_cases i <;> rfl
  have R : n10111110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111100V,n101111101V⟩

def n101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,2048),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1011111110T n1011111111T
theorem n101111111V : n101111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111111B := by
  change _ ∧ n1011111110T.valid _ _ (n101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111111T.valid _ _ (n101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1011111110B := by funext i; fin_cases i <;> rfl
  have R : n101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011111110V,n1011111111V⟩

def n10111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n101111110T n101111111T
theorem n10111111V : n10111111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111111B := by
  change _ ∧ n101111110T.valid _ _ (n10111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111111T.valid _ _ (n10111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n101111110B := by funext i; fin_cases i <;> rfl
  have R : n10111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111110V,n101111111V⟩

def n1011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n10111110T n10111111T
theorem n1011111V : n1011111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011111B := by
  change _ ∧ n10111110T.valid _ _ (n1011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111111T.valid _ _ (n1011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n10111110B := by funext i; fin_cases i <;> rfl
  have R : n1011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n10111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111110V,n10111111V⟩

def n101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1011110T n1011111T
theorem n101111V : n101111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111B := by
  change _ ∧ n1011110T.valid _ _ (n101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011111T.valid _ _ (n101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1011110B := by funext i; fin_cases i <;> rfl
  have R : n101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110V,n1011111V⟩

def n10111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(0,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n101110T n101111T
theorem n10111V : n10111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10111B := by
  change _ ∧ n101110T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n101111T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n101110B := by funext i; fin_cases i <;> rfl
  have R : n10111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110V,n101111V⟩

def n1011B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n10110T n10111T
theorem n1011V : n1011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011B := by
  change _ ∧ n10110T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n10111T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n10110B := by funext i; fin_cases i <;> rfl
  have R : n1011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n10111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110V,n10111V⟩

def n101B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1010T n1011T
theorem n101V : n101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101B := by
  change _ ∧ n1010T.valid _ _ (n101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1011T.valid _ _ (n101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1010B := by funext i; fin_cases i <;> rfl
  have R : n101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010V,n1011V⟩

def n10B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,2048),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n100T n101T
theorem n10V : n10T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10B := by
  change _ ∧ n100T.valid _ _ (n10B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n101T.valid _ _ (n10B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n10B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n100B := by funext i; fin_cases i <;> rfl
  have R : n10B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100V,n101V⟩

def n1100101110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(1792,2048),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11001011101110110T n11001011101110111T
theorem n1100101110111011V : n1100101110111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1100101110111011B := by
  change _ ∧ n11001011101110110T.valid _ _ (n1100101110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011101110111T.valid _ _ (n1100101110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11001011101110110B := by funext i; fin_cases i <;> rfl
  have R : n1100101110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11001011101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001011101110110V,n11001011101110111V⟩

def n110010111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(1792,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1100101110111010T n1100101110111011T
theorem n110010111011101V : n110010111011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n110010111011101B := by
  change _ ∧ n1100101110111010T.valid _ _ (n110010111011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101110111011T.valid _ _ (n110010111011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010111011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1100101110111010B := by funext i; fin_cases i <;> rfl
  have R : n110010111011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1100101110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100101110111010V,n1100101110111011V⟩

def n11001011101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001011101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n110010111011100T n110010111011101T
theorem n11001011101110V : n11001011101110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11001011101110B := by
  change _ ∧ n110010111011100T.valid _ _ (n11001011101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n110010111011101T.valid _ _ (n11001011101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001011101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n110010111011100B := by funext i; fin_cases i <;> rfl
  have R : n11001011101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n110010111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010111011100V,n110010111011101V⟩

def n1100101110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11001011101110T n11001011101111T
theorem n1100101110111V : n1100101110111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1100101110111B := by
  change _ ∧ n11001011101110T.valid _ _ (n1100101110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011101111T.valid _ _ (n1100101110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11001011101110B := by funext i; fin_cases i <;> rfl
  have R : n1100101110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11001011101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001011101110V,n11001011101111V⟩

def n110010111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1100101110110T n1100101110111T
theorem n110010111011V : n110010111011T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n110010111011B := by
  change _ ∧ n1100101110110T.valid _ _ (n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101110111T.valid _ _ (n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1100101110110B := by funext i; fin_cases i <;> rfl
  have R : n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1100101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100101110110V,n1100101110111V⟩

def n11001011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110010111010T n110010111011T
theorem n11001011101V : n11001011101T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n11001011101B := by
  change _ ∧ n110010111010T.valid _ _ (n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110010111011T.valid _ _ (n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110010111010B := by funext i; fin_cases i <;> rfl
  have R : n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110010111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010111010V,n110010111011V⟩

end HTTrees.Section8.CertJ7R3
