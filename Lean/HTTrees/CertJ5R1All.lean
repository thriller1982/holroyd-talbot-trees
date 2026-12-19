module

public import HTTrees.CertJ5R1Chunk1
public import HTTrees.CertJ5R1Chunk2
public import HTTrees.CertJ5R1Chunk3
public import HTTrees.CertJ5R1Chunk4
public import HTTrees.CertJ5R1Chunk5
public import HTTrees.CertJ5R1Chunk6
public import HTTrees.CertJ5R1Chunk7
public import HTTrees.CertJ5R1Chunk8
public import HTTrees.CertJ5R1Chunk9
public import HTTrees.CertJ5R1Chunk10
public import HTTrees.CertJ5R1Chunk11
public import HTTrees.CertJ5R1Chunk12
public import HTTrees.CertJ5R1Chunk13
public import HTTrees.CertJ5R1Chunk14
public import HTTrees.CertJ5R1Chunk15
public import HTTrees.CertJ5R1Chunk16
public import HTTrees.CertJ5R1Chunk17
public import HTTrees.CertJ5R1Chunk18
public import HTTrees.CertJ5R1Chunk19
public import HTTrees.CertJ5R1Chunk20
public import HTTrees.CertJ5R1Chunk21
public import HTTrees.CertJ5R1Chunk22
public import HTTrees.CertJ5R1Chunk23
public import HTTrees.CertJ5R1Chunk24
public import HTTrees.CertJ5R1Chunk25
public import HTTrees.CertJ5R1Chunk26
public import HTTrees.CertJ5R1Chunk27
public import HTTrees.CertJ5R1Chunk28
public import HTTrees.CertJ5R1Chunk29
public import HTTrees.CertJ5R1Chunk30
public import HTTrees.CertJ5R1Chunk31
public import HTTrees.CertJ5R1Chunk32
public import HTTrees.CertJ5R1Chunk33
public import HTTrees.CertJ5R1Chunk34

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110010T n10110011T
theorem n1011001V : n1011001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011001B := by
  change _ ∧ n10110010T.valid _ _ (n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110011T.valid _ _ (n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110010B := by funext i; fin_cases i <;> rfl
  have R : n1011001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110010V,n10110011V⟩

def n101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011000T n1011001T
theorem n101100V : n101100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101100B := by
  change _ ∧ n1011000T.valid _ _ (n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011001T.valid _ _ (n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011000B := by funext i; fin_cases i <;> rfl
  have R : n101100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011000V,n1011001V⟩

def n101101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011010010T n1011010011T
theorem n101101001V : n101101001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101001B := by
  change _ ∧ n1011010010T.valid _ _ (n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010011T.valid _ _ (n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011010010B := by funext i; fin_cases i <;> rfl
  have R : n101101001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010010V,n1011010011V⟩

def n10110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101000T n101101001T
theorem n10110100V : n10110100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110100B := by
  change _ ∧ n101101000T.valid _ _ (n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101001T.valid _ _ (n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101000B := by funext i; fin_cases i <;> rfl
  have R : n10110100B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101000V,n101101001V⟩

def n1011010110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101100T n10110101101T
theorem n1011010110V : n1011010110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010110B := by
  change _ ∧ n10110101100T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101101T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101100B := by funext i; fin_cases i <;> rfl
  have R : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101100V,n10110101101V⟩

def n101101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011010110T n1011010111T
theorem n101101011V : n101101011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011B := by
  change _ ∧ n1011010110T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011010110B := by funext i; fin_cases i <;> rfl
  have R : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010110V,n1011010111V⟩

def n10110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101010T n101101011T
theorem n10110101V : n10110101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110101B := by
  change _ ∧ n101101010T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101010B := by funext i; fin_cases i <;> rfl
  have R : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101010V,n101101011V⟩

def n1011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110100T n10110101T
theorem n1011010V : n1011010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010B := by
  change _ ∧ n10110100T.valid _ _ (n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101T.valid _ _ (n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110100B := by funext i; fin_cases i <;> rfl
  have R : n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110100V,n10110101V⟩

def n101101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011000T n1011011001T
theorem n101101100V : n101101100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101100B := by
  change _ ∧ n1011011000T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011001T.valid _ _ (n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011000B := by funext i; fin_cases i <;> rfl
  have R : n101101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011000V,n1011011001V⟩

def n10110110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101100T n101101101T
theorem n10110110V : n10110110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110B := by
  change _ ∧ n101101100T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101101T.valid _ _ (n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101100B := by funext i; fin_cases i <;> rfl
  have R : n10110110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101100V,n101101101V⟩

def n1011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110110T n10110111T
theorem n1011011V : n1011011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011B := by
  change _ ∧ n10110110T.valid _ _ (n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110111T.valid _ _ (n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110110B := by funext i; fin_cases i <;> rfl
  have R : n1011011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110V,n10110111V⟩

def n101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010T n1011011T
theorem n101101V : n101101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101B := by
  change _ ∧ n1011010T.valid _ _ (n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011T.valid _ _ (n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010B := by funext i; fin_cases i <;> rfl
  have R : n101101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010V,n1011011V⟩

def n10110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101100T n101101T
theorem n10110V : n10110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110B := by
  change _ ∧ n101100T.valid _ _ (n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101T.valid _ _ (n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101100B := by funext i; fin_cases i <;> rfl
  have R : n10110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101100V,n101101V⟩

def n101110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100010T n1011100011T
theorem n101110001V : n101110001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110001B := by
  change _ ∧ n1011100010T.valid _ _ (n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100011T.valid _ _ (n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100010B := by funext i; fin_cases i <;> rfl
  have R : n101110001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100010V,n1011100011V⟩

def n10111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110000T n101110001T
theorem n10111000V : n10111000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111000B := by
  change _ ∧ n101110000T.valid _ _ (n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110001T.valid _ _ (n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110000B := by funext i; fin_cases i <;> rfl
  have R : n10111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110000V,n101110001V⟩

def n101110010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3712),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011100100T n1011100101T
theorem n101110010V : n101110010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110010B := by
  change _ ∧ n1011100100T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011100101T.valid _ _ (n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011100100B := by funext i; fin_cases i <;> rfl
  have R : n101110010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100100V,n1011100101V⟩

def n10111001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

def n1011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,3840),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111000T n10111001T
theorem n1011100V : n1011100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011100B := by
  change _ ∧ n10111000T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111001T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111000B := by funext i; fin_cases i <;> rfl
  have R : n1011100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000V,n10111001V⟩

def n1011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3840,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10111010T n10111011T
theorem n1011101V : n1011101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011101B := by
  change _ ∧ n10111010T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111011T.valid _ _ (n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10111010B := by funext i; fin_cases i <;> rfl
  have R : n1011101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111010V,n10111011V⟩

def n101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011100T n1011101T
theorem n101110V : n101110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110B := by
  change _ ∧ n1011100T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011101T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011100B := by funext i; fin_cases i <;> rfl
  have R : n101110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100V,n1011101V⟩

def n101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011110T n1011111T
theorem n101111V : n101111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101111B := by
  change _ ∧ n1011110T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011111T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011110B := by funext i; fin_cases i <;> rfl
  have R : n101111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110V,n1011111V⟩

def n10111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110T n101111T
theorem n10111V : n10111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111B := by
  change _ ∧ n101110T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101111T.valid _ _ (n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110B := by funext i; fin_cases i <;> rfl
  have R : n10111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110V,n101111V⟩

def n1011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110T n10111T
theorem n1011V : n1011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011B := by
  change _ ∧ n10110T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111T.valid _ _ (n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110B := by funext i; fin_cases i <;> rfl
  have R : n1011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110V,n10111V⟩

def n101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1010T n1011T
theorem n101V : n101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101B := by
  change _ ∧ n1010T.valid _ _ (n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011T.valid _ _ (n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1010B := by funext i; fin_cases i <;> rfl
  have R : n101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010V,n1011V⟩

def n10B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n100T n101T
theorem n10V : n10T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10B := by
  change _ ∧ n100T.valid _ _ (n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101T.valid _ _ (n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n100B := by funext i; fin_cases i <;> rfl
  have R : n10B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100V,n101V⟩

def n1110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100000T n11100001T
theorem n1110000V : n1110000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1110000B := by
  change _ ∧ n11100000T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100001T.valid _ _ (n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100000B := by funext i; fin_cases i <;> rfl
  have R : n1110000B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100000V,n11100001V⟩

def n111000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1110000T n1110001T
theorem n111000V : n111000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n111000B := by
  change _ ∧ n1110000T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1110000B := by funext i; fin_cases i <;> rfl
  have R : n111000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000V,n1110001V⟩

def n11100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3584),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n111000T n111001T
theorem n11100V : n11100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n11100B := by
  change _ ∧ n111000T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n111001T.valid _ _ (n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n111000B := by funext i; fin_cases i <;> rfl
  have R : n11100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000V,n111001V⟩

def n1110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

def n1B : GridBox (Fin System.j5.ncut) := fun i => (#[(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10T n11T
theorem n1V : n1T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1B := by
  change _ ∧ n10T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10B := by funext i; fin_cases i <;> rfl
  have R : n1B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10V,n11V⟩

def nRootB : GridBox (Fin System.j5.ncut) := fun i => (#[(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def nRootT : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n0T n1T
theorem nRootV : nRootT.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) nRootB := by
  change _ ∧ n0T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n0B := by funext i; fin_cases i <;> rfl
  have R : nRootB.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n0V,n1V⟩

theorem verified : nRootT.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) (unitGrid System.j5) := by
  have E : unitGrid System.j5 = nRootB := by funext i; fin_cases i <;> rfl
  rw [E]
  exact nRootV

#print axioms verified

end HTTrees.Section8.CertJ5R1
