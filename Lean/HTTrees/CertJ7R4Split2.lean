module

public import HTTrees.CertJ7R4Split1

@[expose] public section

namespace HTTrees.Section8.CertJ7R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n110010111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1100101110110T n1100101110111T
theorem n110010111011V : n110010111011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110010111011B := by
  change _ ∧ n1100101110110T.valid _ _ (n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101110111T.valid _ _ (n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1100101110110B := by funext i; fin_cases i <;> rfl
  have R : n110010111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1100101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100101110110V,n1100101110111V⟩

def n11001011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110010111010T n110010111011T
theorem n11001011101V : n11001011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11001011101B := by
  change _ ∧ n110010111010T.valid _ _ (n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110010111011T.valid _ _ (n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110010111010B := by funext i; fin_cases i <;> rfl
  have R : n11001011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110010111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010111010V,n110010111011V⟩

def n1100101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11001011100T n11001011101T
theorem n1100101110V : n1100101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100101110B := by
  change _ ∧ n11001011100T.valid _ _ (n1100101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011101T.valid _ _ (n1100101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11001011100B := by funext i; fin_cases i <;> rfl
  have R : n1100101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11001011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001011100V,n11001011101V⟩

def n1100101111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,3072),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11001011111110T n11001011111111T
theorem n1100101111111V : n1100101111111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100101111111B := by
  change _ ∧ n11001011111110T.valid _ _ (n1100101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011111111T.valid _ _ (n1100101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11001011111110B := by funext i; fin_cases i <;> rfl
  have R : n1100101111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11001011111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001011111110V,n11001011111111V⟩

def n110010111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1536,2048),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1100101111110T n1100101111111T
theorem n110010111111V : n110010111111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110010111111B := by
  change _ ∧ n1100101111110T.valid _ _ (n110010111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101111111T.valid _ _ (n110010111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1100101111110B := by funext i; fin_cases i <;> rfl
  have R : n110010111111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1100101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100101111110V,n1100101111111V⟩

def n11001011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1536,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110010111110T n110010111111T
theorem n11001011111V : n11001011111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11001011111B := by
  change _ ∧ n110010111110T.valid _ _ (n11001011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110010111111T.valid _ _ (n11001011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110010111110B := by funext i; fin_cases i <;> rfl
  have R : n11001011111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010111110V,n110010111111V⟩

def n1100101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11001011110T n11001011111T
theorem n1100101111V : n1100101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100101111B := by
  change _ ∧ n11001011110T.valid _ _ (n1100101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011111T.valid _ _ (n1100101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11001011110B := by funext i; fin_cases i <;> rfl
  have R : n1100101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11001011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001011110V,n11001011111V⟩

def n110010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1100101110T n1100101111T
theorem n110010111V : n110010111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110010111B := by
  change _ ∧ n1100101110T.valid _ _ (n110010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101111T.valid _ _ (n110010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1100101110B := by funext i; fin_cases i <;> rfl
  have R : n110010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1100101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100101110V,n1100101111V⟩

def n11001011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110010110T n110010111T
theorem n11001011V : n11001011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11001011B := by
  change _ ∧ n110010110T.valid _ _ (n11001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110010111T.valid _ _ (n11001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110010110B := by funext i; fin_cases i <;> rfl
  have R : n11001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010110V,n110010111V⟩

def n1100101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11001010T n11001011T
theorem n1100101V : n1100101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100101B := by
  change _ ∧ n11001010T.valid _ _ (n1100101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001011T.valid _ _ (n1100101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11001010B := by funext i; fin_cases i <;> rfl
  have R : n1100101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001010V,n11001011V⟩

def n110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1100100T n1100101T
theorem n110010V : n110010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110010B := by
  change _ ∧ n1100100T.valid _ _ (n110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100101T.valid _ _ (n110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1100100B := by funext i; fin_cases i <;> rfl
  have R : n110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100100V,n1100101V⟩

def n110011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1100111110T n1100111111T
theorem n110011111V : n110011111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110011111B := by
  change _ ∧ n1100111110T.valid _ _ (n110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100111111T.valid _ _ (n110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1100111110B := by funext i; fin_cases i <;> rfl
  have R : n110011111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1100111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100111110V,n1100111111V⟩

def n11001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110011110T n110011111T
theorem n11001111V : n11001111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11001111B := by
  change _ ∧ n110011110T.valid _ _ (n11001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110011111T.valid _ _ (n11001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110011110B := by funext i; fin_cases i <;> rfl
  have R : n11001111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110011110V,n110011111V⟩

def n1100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11001110T n11001111T
theorem n1100111V : n1100111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100111B := by
  change _ ∧ n11001110T.valid _ _ (n1100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001111T.valid _ _ (n1100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11001110B := by funext i; fin_cases i <;> rfl
  have R : n1100111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11001110V,n11001111V⟩

def n110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1100110T n1100111T
theorem n110011V : n110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110011B := by
  change _ ∧ n1100110T.valid _ _ (n110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1100111T.valid _ _ (n110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1100110B := by funext i; fin_cases i <;> rfl
  have R : n110011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100110V,n1100111V⟩

def n11001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n110010T n110011T
theorem n11001V : n11001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11001B := by
  change _ ∧ n110010T.valid _ _ (n11001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n110011T.valid _ _ (n11001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n110010B := by funext i; fin_cases i <;> rfl
  have R : n11001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010V,n110011V⟩

def n1100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11000T n11001T
theorem n1100V : n1100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1100B := by
  change _ ∧ n11000T.valid _ _ (n1100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11001T.valid _ _ (n1100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11000B := by funext i; fin_cases i <;> rfl
  have R : n1100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000V,n11001V⟩

def n1101101010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11011010101010T n11011010101011T
theorem n1101101010101V : n1101101010101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101010101B := by
  change _ ∧ n11011010101010T.valid _ _ (n1101101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011010101011T.valid _ _ (n1101101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11011010101010B := by funext i; fin_cases i <;> rfl
  have R : n1101101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11011010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011010101010V,n11011010101011V⟩

def n110110101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101010100T n1101101010101T
theorem n110110101010V : n110110101010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110101010B := by
  change _ ∧ n1101101010100T.valid _ _ (n110110101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101010101T.valid _ _ (n110110101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101010100B := by funext i; fin_cases i <;> rfl
  have R : n110110101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101010100V,n1101101010101V⟩

def n1101101010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11011010101110T n11011010101111T
theorem n1101101010111V : n1101101010111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101010111B := by
  change _ ∧ n11011010101110T.valid _ _ (n1101101010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011010101111T.valid _ _ (n1101101010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11011010101110B := by funext i; fin_cases i <;> rfl
  have R : n1101101010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11011010101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011010101110V,n11011010101111V⟩

def n110110101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101010110T n1101101010111T
theorem n110110101011V : n110110101011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110101011B := by
  change _ ∧ n1101101010110T.valid _ _ (n110110101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101010111T.valid _ _ (n110110101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101010110B := by funext i; fin_cases i <;> rfl
  have R : n110110101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101010110V,n1101101010111V⟩

def n11011010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110110101010T n110110101011T
theorem n11011010101V : n11011010101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011010101B := by
  change _ ∧ n110110101010T.valid _ _ (n11011010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110110101011T.valid _ _ (n11011010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110110101010B := by funext i; fin_cases i <;> rfl
  have R : n11011010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110110101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110101010V,n110110101011V⟩

def n1101101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11011010100T n11011010101T
theorem n1101101010V : n1101101010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101010B := by
  change _ ∧ n11011010100T.valid _ _ (n1101101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011010101T.valid _ _ (n1101101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11011010100B := by funext i; fin_cases i <;> rfl
  have R : n1101101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11011010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011010100V,n11011010101V⟩

def n110110101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101011100T n1101101011101T
theorem n110110101110V : n110110101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110101110B := by
  change _ ∧ n1101101011100T.valid _ _ (n110110101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101011101T.valid _ _ (n110110101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101011100B := by funext i; fin_cases i <;> rfl
  have R : n110110101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101011100V,n1101101011101V⟩

def n110110101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101011110T n1101101011111T
theorem n110110101111V : n110110101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110101111B := by
  change _ ∧ n1101101011110T.valid _ _ (n110110101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101011111T.valid _ _ (n110110101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101011110B := by funext i; fin_cases i <;> rfl
  have R : n110110101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101011110V,n1101101011111V⟩

def n11011010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1536,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110110101110T n110110101111T
theorem n11011010111V : n11011010111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011010111B := by
  change _ ∧ n110110101110T.valid _ _ (n11011010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110110101111T.valid _ _ (n11011010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110110101110B := by funext i; fin_cases i <;> rfl
  have R : n11011010111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110101110V,n110110101111V⟩

def n1101101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11011010110T n11011010111T
theorem n1101101011V : n1101101011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101011B := by
  change _ ∧ n11011010110T.valid _ _ (n1101101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011010111T.valid _ _ (n1101101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11011010110B := by funext i; fin_cases i <;> rfl
  have R : n1101101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11011010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011010110V,n11011010111V⟩

def n110110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1101101010T n1101101011T
theorem n110110101V : n110110101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110101B := by
  change _ ∧ n1101101010T.valid _ _ (n110110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101011T.valid _ _ (n110110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1101101010B := by funext i; fin_cases i <;> rfl
  have R : n110110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101010V,n1101101011V⟩

def n11011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110110100T n110110101T
theorem n11011010V : n11011010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011010B := by
  change _ ∧ n110110100T.valid _ _ (n11011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110110101T.valid _ _ (n11011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110110100B := by funext i; fin_cases i <;> rfl
  have R : n11011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110100V,n110110101V⟩

def n1101101110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11011011101010T n11011011101011T
theorem n1101101110101V : n1101101110101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101110101B := by
  change _ ∧ n11011011101010T.valid _ _ (n1101101110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011011101011T.valid _ _ (n1101101110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11011011101010B := by funext i; fin_cases i <;> rfl
  have R : n1101101110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11011011101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011011101010V,n11011011101011V⟩

def n110110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101110100T n1101101110101T
theorem n110110111010V : n110110111010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110111010B := by
  change _ ∧ n1101101110100T.valid _ _ (n110110111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101110101T.valid _ _ (n110110111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101110100B := by funext i; fin_cases i <;> rfl
  have R : n110110111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101110100V,n1101101110101V⟩

def n110110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1101101110110T n1101101110111T
theorem n110110111011V : n110110111011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110111011B := by
  change _ ∧ n1101101110110T.valid _ _ (n110110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101110111T.valid _ _ (n110110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1101101110110B := by funext i; fin_cases i <;> rfl
  have R : n110110111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1101101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101110110V,n1101101110111V⟩

def n11011011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1536,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n110110111010T n110110111011T
theorem n11011011101V : n11011011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011011101B := by
  change _ ∧ n110110111010T.valid _ _ (n11011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n110110111011T.valid _ _ (n11011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n110110111010B := by funext i; fin_cases i <;> rfl
  have R : n11011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n110110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110111010V,n110110111011V⟩

def n1101101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11011011100T n11011011101T
theorem n1101101110V : n1101101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101110B := by
  change _ ∧ n11011011100T.valid _ _ (n1101101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011011101T.valid _ _ (n1101101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11011011100B := by funext i; fin_cases i <;> rfl
  have R : n1101101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011011100V,n11011011101V⟩

def n1101101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11011011110T n11011011111T
theorem n1101101111V : n1101101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101111B := by
  change _ ∧ n11011011110T.valid _ _ (n1101101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011011111T.valid _ _ (n1101101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11011011110B := by funext i; fin_cases i <;> rfl
  have R : n1101101111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11011011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011011110V,n11011011111V⟩

def n110110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1101101110T n1101101111T
theorem n110110111V : n110110111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110111B := by
  change _ ∧ n1101101110T.valid _ _ (n110110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101111T.valid _ _ (n110110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1101101110B := by funext i; fin_cases i <;> rfl
  have R : n110110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101101110V,n1101101111V⟩

def n11011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110110110T n110110111T
theorem n11011011V : n11011011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011011B := by
  change _ ∧ n110110110T.valid _ _ (n11011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110110111T.valid _ _ (n11011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110110110B := by funext i; fin_cases i <;> rfl
  have R : n11011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110110V,n110110111V⟩

def n1101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11011010T n11011011T
theorem n1101101V : n1101101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101101B := by
  change _ ∧ n11011010T.valid _ _ (n1101101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011011T.valid _ _ (n1101101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11011010B := by funext i; fin_cases i <;> rfl
  have R : n1101101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011010V,n11011011V⟩

def n110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1101100T n1101101T
theorem n110110V : n110110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110110B := by
  change _ ∧ n1101100T.valid _ _ (n110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101101T.valid _ _ (n110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1101100B := by funext i; fin_cases i <;> rfl
  have R : n110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101100V,n1101101V⟩

def n110111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1101111010T n1101111011T
theorem n110111101V : n110111101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110111101B := by
  change _ ∧ n1101111010T.valid _ _ (n110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101111011T.valid _ _ (n110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1101111010B := by funext i; fin_cases i <;> rfl
  have R : n110111101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101111010V,n1101111011V⟩

def n11011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110111100T n110111101T
theorem n11011110V : n11011110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011110B := by
  change _ ∧ n110111100T.valid _ _ (n11011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110111101T.valid _ _ (n11011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110111100B := by funext i; fin_cases i <;> rfl
  have R : n11011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110111100V,n110111101V⟩

def n110111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1101111110T n1101111111T
theorem n110111111V : n110111111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110111111B := by
  change _ ∧ n1101111110T.valid _ _ (n110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101111111T.valid _ _ (n110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1101111110B := by funext i; fin_cases i <;> rfl
  have R : n110111111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1101111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101111110V,n1101111111V⟩

def n11011111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n110111110T n110111111T
theorem n11011111V : n11011111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011111B := by
  change _ ∧ n110111110T.valid _ _ (n11011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n110111111T.valid _ _ (n11011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n110111110B := by funext i; fin_cases i <;> rfl
  have R : n11011111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n110111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110111110V,n110111111V⟩

def n1101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(1024,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11011110T n11011111T
theorem n1101111V : n1101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101111B := by
  change _ ∧ n11011110T.valid _ _ (n1101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011111T.valid _ _ (n1101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11011110B := by funext i; fin_cases i <;> rfl
  have R : n1101111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11011110V,n11011111V⟩

def n110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1101110T n1101111T
theorem n110111V : n110111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110111B := by
  change _ ∧ n1101110T.valid _ _ (n110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101111T.valid _ _ (n110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1101110B := by funext i; fin_cases i <;> rfl
  have R : n110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101110V,n1101111V⟩

def n11011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n110110T n110111T
theorem n11011V : n11011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11011B := by
  change _ ∧ n110110T.valid _ _ (n11011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n110111T.valid _ _ (n11011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n110110B := by funext i; fin_cases i <;> rfl
  have R : n11011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110110V,n110111V⟩

def n1101B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11010T n11011T
theorem n1101V : n1101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1101B := by
  change _ ∧ n11010T.valid _ _ (n1101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11011T.valid _ _ (n1101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11010B := by funext i; fin_cases i <;> rfl
  have R : n1101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11010V,n11011V⟩

def n110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1100T n1101T
theorem n110V : n110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n110B := by
  change _ ∧ n1100T.valid _ _ (n110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1101T.valid _ _ (n110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1100B := by funext i; fin_cases i <;> rfl
  have R : n110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100V,n1101V⟩

def n11101001100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001100110T n111010011001100111T
theorem n11101001100110011V : n11101001100110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100110011B := by
  change _ ∧ n111010011001100110T.valid _ _ (n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001100111T.valid _ _ (n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001100110B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100110V,n111010011001100111V⟩

def n1110100110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110010T n11101001100110011T
theorem n1110100110011001V : n1110100110011001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011001B := by
  change _ ∧ n11101001100110010T.valid _ _ (n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110011T.valid _ _ (n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110010V,n11101001100110011V⟩

def n111010011001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011000T n1110100110011001T
theorem n111010011001100V : n111010011001100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001100B := by
  change _ ∧ n1110100110011000T.valid _ _ (n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011001T.valid _ _ (n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011000B := by funext i; fin_cases i <;> rfl
  have R : n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011000V,n1110100110011001V⟩

def n1110100110011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110100T n11101001100110101T
theorem n1110100110011010V : n1110100110011010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011010B := by
  change _ ∧ n11101001100110100T.valid _ _ (n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110101T.valid _ _ (n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110100V,n11101001100110101V⟩

def n111010011001101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110011011000T n1110100110011011001T
theorem n111010011001101100V : n111010011001101100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001101100B := by
  change _ ∧ n1110100110011011000T.valid _ _ (n111010011001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011011001T.valid _ _ (n111010011001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110011011000B := by funext i; fin_cases i <;> rfl
  have R : n111010011001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011011000V,n1110100110011011001V⟩

def n11101001100110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001101100T n111010011001101101T
theorem n11101001100110110V : n11101001100110110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100110110B := by
  change _ ∧ n111010011001101100T.valid _ _ (n11101001100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001101101T.valid _ _ (n11101001100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001101100B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001101100V,n111010011001101101V⟩

def n11101001100110111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2304,2432),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010011001101110010T n111010011001101110011T
theorem n11101001100110111001V : n11101001100110111001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100110111001B := by
  change _ ∧ n111010011001101110010T.valid _ _ (n11101001100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001101110011T.valid _ _ (n11101001100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010011001101110010B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010011001101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001101110010V,n111010011001101110011V⟩

def n1110100110011011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2304,2432),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001100110111000T n11101001100110111001T
theorem n1110100110011011100V : n1110100110011011100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011011100B := by
  change _ ∧ n11101001100110111000T.valid _ _ (n1110100110011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110111001T.valid _ _ (n1110100110011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001100110111000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001100110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110111000V,n11101001100110111001V⟩

def n1110100110011011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2432,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001100110111010T n11101001100110111011T
theorem n1110100110011011101V : n1110100110011011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011011101B := by
  change _ ∧ n11101001100110111010T.valid _ _ (n1110100110011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110111011T.valid _ _ (n1110100110011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001100110111010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001100110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110111010V,n11101001100110111011V⟩

def n111010011001101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110011011100T n1110100110011011101T
theorem n111010011001101110V : n111010011001101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001101110B := by
  change _ ∧ n1110100110011011100T.valid _ _ (n111010011001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011011101T.valid _ _ (n111010011001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110011011100B := by funext i; fin_cases i <;> rfl
  have R : n111010011001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011011100V,n1110100110011011101V⟩

def n11101001100110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001101110T n111010011001101111T
theorem n11101001100110111V : n11101001100110111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100110111B := by
  change _ ∧ n111010011001101110T.valid _ _ (n11101001100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001101111T.valid _ _ (n11101001100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001101110B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001101110V,n111010011001101111V⟩

def n1110100110011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110110T n11101001100110111T
theorem n1110100110011011V : n1110100110011011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011011B := by
  change _ ∧ n11101001100110110T.valid _ _ (n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110111T.valid _ _ (n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110110V,n11101001100110111V⟩

def n111010011001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011010T n1110100110011011T
theorem n111010011001101V : n111010011001101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001101B := by
  change _ ∧ n1110100110011010T.valid _ _ (n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011011T.valid _ _ (n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011010B := by funext i; fin_cases i <;> rfl
  have R : n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011010V,n1110100110011011V⟩

def n11101001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011001100T n111010011001101T
theorem n11101001100110V : n11101001100110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100110B := by
  change _ ∧ n111010011001100T.valid _ _ (n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001101T.valid _ _ (n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011001100B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100V,n111010011001101V⟩

def n1110100110011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100111010T n11101001100111011T
theorem n1110100110011101V : n1110100110011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011101B := by
  change _ ∧ n11101001100111010T.valid _ _ (n1110100110011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100111011T.valid _ _ (n1110100110011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100111010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100111010V,n11101001100111011V⟩

def n111010011001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011100T n1110100110011101T
theorem n111010011001110V : n111010011001110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001110B := by
  change _ ∧ n1110100110011100T.valid _ _ (n111010011001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011101T.valid _ _ (n111010011001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011100B := by funext i; fin_cases i <;> rfl
  have R : n111010011001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011100V,n1110100110011101V⟩

def n111010011001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011110T n1110100110011111T
theorem n111010011001111V : n111010011001111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001111B := by
  change _ ∧ n1110100110011110T.valid _ _ (n111010011001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011111T.valid _ _ (n111010011001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011110B := by funext i; fin_cases i <;> rfl
  have R : n111010011001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011110V,n1110100110011111V⟩

def n11101001100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011001110T n111010011001111T
theorem n11101001100111V : n11101001100111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100111B := by
  change _ ∧ n111010011001110T.valid _ _ (n11101001100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001111T.valid _ _ (n11101001100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011001110B := by funext i; fin_cases i <;> rfl
  have R : n11101001100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001110V,n111010011001111V⟩

def n1110100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001100110T n11101001100111T
theorem n1110100110011V : n1110100110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110011B := by
  change _ ∧ n11101001100110T.valid _ _ (n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100111T.valid _ _ (n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001100110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110V,n11101001100111V⟩

def n111010011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110010T n1110100110011T
theorem n111010011001V : n111010011001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011001B := by
  change _ ∧ n1110100110010T.valid _ _ (n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011T.valid _ _ (n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110010B := by funext i; fin_cases i <;> rfl
  have R : n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010V,n1110100110011V⟩

def n11101001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011000T n111010011001T
theorem n11101001100V : n11101001100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001100B := by
  change _ ∧ n111010011000T.valid _ _ (n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001T.valid _ _ (n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011000B := by funext i; fin_cases i <;> rfl
  have R : n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011000V,n111010011001V⟩

def n1110100110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001101010T n11101001101011T
theorem n1110100110101V : n1110100110101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110101B := by
  change _ ∧ n11101001101010T.valid _ _ (n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101011T.valid _ _ (n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001101010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101010V,n11101001101011V⟩

def n111010011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110100T n1110100110101T
theorem n111010011010V : n111010011010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011010B := by
  change _ ∧ n1110100110100T.valid _ _ (n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110101T.valid _ _ (n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110100B := by funext i; fin_cases i <;> rfl
  have R : n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110100V,n1110100110101V⟩

def n1110100110111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001101110000T n11101001101110001T
theorem n1110100110111000V : n1110100110111000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110111000B := by
  change _ ∧ n11101001101110000T.valid _ _ (n1110100110111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101110001T.valid _ _ (n1110100110111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001101110000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101110000V,n11101001101110001V⟩

def n1110100110111001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2560,2688),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110111001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001101110010000T n11101001101110010001T
theorem n1110100110111001000V : n1110100110111001000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110111001000B := by
  change _ ∧ n11101001101110010000T.valid _ _ (n1110100110111001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101110010001T.valid _ _ (n1110100110111001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110111001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001101110010000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110111001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001101110010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101110010000V,n11101001101110010001V⟩

def n111010011011100100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011100100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110111001000T n1110100110111001001T
theorem n111010011011100100V : n111010011011100100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011011100100B := by
  change _ ∧ n1110100110111001000T.valid _ _ (n111010011011100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111001001T.valid _ _ (n111010011011100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110111001000B := by funext i; fin_cases i <;> rfl
  have R : n111010011011100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110111001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110111001000V,n1110100110111001001V⟩

def n11101001101110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101110010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011011100100T n111010011011100101T
theorem n11101001101110010V : n11101001101110010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001101110010B := by
  change _ ∧ n111010011011100100T.valid _ _ (n11101001101110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011100101T.valid _ _ (n11101001101110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011011100100B := by funext i; fin_cases i <;> rfl
  have R : n11101001101110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011011100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011011100100V,n111010011011100101V⟩

def n1110100110111001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2560,2688),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110111001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001101110011000T n11101001101110011001T
theorem n1110100110111001100V : n1110100110111001100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110111001100B := by
  change _ ∧ n11101001101110011000T.valid _ _ (n1110100110111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101110011001T.valid _ _ (n1110100110111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001101110011000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001101110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101110011000V,n11101001101110011001V⟩

def n111010011011100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110111001100T n1110100110111001101T
theorem n111010011011100110V : n111010011011100110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011011100110B := by
  change _ ∧ n1110100110111001100T.valid _ _ (n111010011011100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111001101T.valid _ _ (n111010011011100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110111001100B := by funext i; fin_cases i <;> rfl
  have R : n111010011011100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110111001100V,n1110100110111001101V⟩

def n11101001101110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011011100110T n111010011011100111T
theorem n11101001101110011V : n11101001101110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001101110011B := by
  change _ ∧ n111010011011100110T.valid _ _ (n11101001101110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011100111T.valid _ _ (n11101001101110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011011100110B := by funext i; fin_cases i <;> rfl
  have R : n11101001101110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011011100110V,n111010011011100111V⟩

def n1110100110111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001101110010T n11101001101110011T
theorem n1110100110111001V : n1110100110111001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110111001B := by
  change _ ∧ n11101001101110010T.valid _ _ (n1110100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101110011T.valid _ _ (n1110100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001101110010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101110010V,n11101001101110011V⟩

def n111010011011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110111000T n1110100110111001T
theorem n111010011011100V : n111010011011100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011011100B := by
  change _ ∧ n1110100110111000T.valid _ _ (n111010011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111001T.valid _ _ (n111010011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110111000B := by funext i; fin_cases i <;> rfl
  have R : n111010011011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110111000V,n1110100110111001V⟩

def n111010011011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110111010T n1110100110111011T
theorem n111010011011101V : n111010011011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011011101B := by
  change _ ∧ n1110100110111010T.valid _ _ (n111010011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111011T.valid _ _ (n111010011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110111010B := by funext i; fin_cases i <;> rfl
  have R : n111010011011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110111010V,n1110100110111011V⟩

def n11101001101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011011100T n111010011011101T
theorem n11101001101110V : n11101001101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001101110B := by
  change _ ∧ n111010011011100T.valid _ _ (n11101001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011101T.valid _ _ (n11101001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011011100B := by funext i; fin_cases i <;> rfl
  have R : n11101001101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011011100V,n111010011011101V⟩

def n1110100110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001101110T n11101001101111T
theorem n1110100110111V : n1110100110111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110111B := by
  change _ ∧ n11101001101110T.valid _ _ (n1110100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101111T.valid _ _ (n1110100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001101110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101110V,n11101001101111V⟩

def n111010011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110110T n1110100110111T
theorem n111010011011V : n111010011011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011011B := by
  change _ ∧ n1110100110110T.valid _ _ (n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111T.valid _ _ (n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110110B := by funext i; fin_cases i <;> rfl
  have R : n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110110V,n1110100110111V⟩

def n11101001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011010T n111010011011T
theorem n11101001101V : n11101001101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001101B := by
  change _ ∧ n111010011010T.valid _ _ (n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011T.valid _ _ (n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011010B := by funext i; fin_cases i <;> rfl
  have R : n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011010V,n111010011011V⟩

def n1110100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101001100T n11101001101T
theorem n1110100110V : n1110100110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100110B := by
  change _ ∧ n11101001100T.valid _ _ (n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101T.valid _ _ (n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101001100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100V,n11101001101V⟩

def n111010011101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,2816),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100111011000T n1110100111011001T
theorem n111010011101100V : n111010011101100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011101100B := by
  change _ ∧ n1110100111011000T.valid _ _ (n111010011101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111011001T.valid _ _ (n111010011101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100111011000B := by funext i; fin_cases i <;> rfl
  have R : n111010011101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100111011000V,n1110100111011001V⟩

def n11101001110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,2816),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011101100T n111010011101101T
theorem n11101001110110V : n11101001110110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001110110B := by
  change _ ∧ n111010011101100T.valid _ _ (n11101001110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011101101T.valid _ _ (n11101001110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011101100B := by funext i; fin_cases i <;> rfl
  have R : n11101001110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011101100V,n111010011101101V⟩

def n1110100111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,3072),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001110110T n11101001110111T
theorem n1110100111011V : n1110100111011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100111011B := by
  change _ ∧ n11101001110110T.valid _ _ (n1110100111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001110111T.valid _ _ (n1110100111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001110110B := by funext i; fin_cases i <;> rfl
  have R : n1110100111011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001110110V,n11101001110111V⟩

def n111010011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100111010T n1110100111011T
theorem n111010011101V : n111010011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011101B := by
  change _ ∧ n1110100111010T.valid _ _ (n111010011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111011T.valid _ _ (n111010011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100111010B := by funext i; fin_cases i <;> rfl
  have R : n111010011101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100111010V,n1110100111011V⟩

def n11101001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011100T n111010011101T
theorem n11101001110V : n11101001110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001110B := by
  change _ ∧ n111010011100T.valid _ _ (n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011101T.valid _ _ (n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011100B := by funext i; fin_cases i <;> rfl
  have R : n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011100V,n111010011101V⟩

def n111010011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100111100T n1110100111101T
theorem n111010011110V : n111010011110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011110B := by
  change _ ∧ n1110100111100T.valid _ _ (n111010011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111101T.valid _ _ (n111010011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100111100B := by funext i; fin_cases i <;> rfl
  have R : n111010011110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100111100V,n1110100111101V⟩

def n11101001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011110T n111010011111T
theorem n11101001111V : n11101001111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001111B := by
  change _ ∧ n111010011110T.valid _ _ (n11101001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011111T.valid _ _ (n11101001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011110B := by funext i; fin_cases i <;> rfl
  have R : n11101001111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011110V,n111010011111V⟩

def n1110100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101001110T n11101001111T
theorem n1110100111V : n1110100111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100111B := by
  change _ ∧ n11101001110T.valid _ _ (n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001111T.valid _ _ (n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101001110B := by funext i; fin_cases i <;> rfl
  have R : n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001110V,n11101001111V⟩

def n111010011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110100110T n1110100111T
theorem n111010011V : n111010011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010011B := by
  change _ ∧ n1110100110T.valid _ _ (n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111T.valid _ _ (n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110100110B := by funext i; fin_cases i <;> rfl
  have R : n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110V,n1110100111V⟩

def n11101001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010010T n111010011T
theorem n11101001V : n11101001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101001B := by
  change _ ∧ n111010010T.valid _ _ (n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011T.valid _ _ (n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010010B := by funext i; fin_cases i <;> rfl
  have R : n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010010V,n111010011V⟩

def n1110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101000T n11101001T
theorem n1110100V : n1110100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110100B := by
  change _ ∧ n11101000T.valid _ _ (n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001T.valid _ _ (n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101000B := by funext i; fin_cases i <;> rfl
  have R : n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101000V,n11101001V⟩

def n111010111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110101110000T n1110101110001T
theorem n111010111000V : n111010111000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010111000B := by
  change _ ∧ n1110101110000T.valid _ _ (n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101110001T.valid _ _ (n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110101110000B := by funext i; fin_cases i <;> rfl
  have R : n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101110000V,n1110101110001V⟩

def n111010111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110101110010T n1110101110011T
theorem n111010111001V : n111010111001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010111001B := by
  change _ ∧ n1110101110010T.valid _ _ (n111010111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101110011T.valid _ _ (n111010111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110101110010B := by funext i; fin_cases i <;> rfl
  have R : n111010111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101110010V,n1110101110011V⟩

def n11101011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010111000T n111010111001T
theorem n11101011100V : n11101011100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101011100B := by
  change _ ∧ n111010111000T.valid _ _ (n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010111001T.valid _ _ (n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010111000B := by funext i; fin_cases i <;> rfl
  have R : n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010111000V,n111010111001V⟩

def n11101011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010111010T n111010111011T
theorem n11101011101V : n11101011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101011101B := by
  change _ ∧ n111010111010T.valid _ _ (n11101011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010111011T.valid _ _ (n11101011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010111010B := by funext i; fin_cases i <;> rfl
  have R : n11101011101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010111010V,n111010111011V⟩

def n1110101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101011100T n11101011101T
theorem n1110101110V : n1110101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101110B := by
  change _ ∧ n11101011100T.valid _ _ (n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101011101T.valid _ _ (n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101011100B := by funext i; fin_cases i <;> rfl
  have R : n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101011100V,n11101011101V⟩

def n111010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110101110T n1110101111T
theorem n111010111V : n111010111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010111B := by
  change _ ∧ n1110101110T.valid _ _ (n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101111T.valid _ _ (n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110101110B := by funext i; fin_cases i <;> rfl
  have R : n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101110V,n1110101111V⟩

def n11101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010110T n111010111T
theorem n11101011V : n11101011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101011B := by
  change _ ∧ n111010110T.valid _ _ (n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010111T.valid _ _ (n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010110B := by funext i; fin_cases i <;> rfl
  have R : n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010110V,n111010111V⟩

def n1110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101010T n11101011T
theorem n1110101V : n1110101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110101B := by
  change _ ∧ n11101010T.valid _ _ (n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101011T.valid _ _ (n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101010B := by funext i; fin_cases i <;> rfl
  have R : n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101010V,n11101011V⟩

def n111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100T n1110101T
theorem n111010V : n111010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111010B := by
  change _ ∧ n1110100T.valid _ _ (n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101T.valid _ _ (n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100B := by funext i; fin_cases i <;> rfl
  have R : n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100V,n1110101V⟩

def n111011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110110010T n1110110011T
theorem n111011001V : n111011001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111011001B := by
  change _ ∧ n1110110010T.valid _ _ (n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110110011T.valid _ _ (n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110110010B := by funext i; fin_cases i <;> rfl
  have R : n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110010V,n1110110011V⟩

def n11101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011000T n111011001T
theorem n11101100V : n11101100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101100B := by
  change _ ∧ n111011000T.valid _ _ (n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011001T.valid _ _ (n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011000B := by funext i; fin_cases i <;> rfl
  have R : n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011000V,n111011001V⟩

def n11101101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111011011000T n111011011001T
theorem n11101101100V : n11101101100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101101100B := by
  change _ ∧ n111011011000T.valid _ _ (n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011011001T.valid _ _ (n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111011011000B := by funext i; fin_cases i <;> rfl
  have R : n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011011000V,n111011011001V⟩

def n1110110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101101100T n11101101101T
theorem n1110110110V : n1110110110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110110110B := by
  change _ ∧ n11101101100T.valid _ _ (n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101101T.valid _ _ (n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101101100B := by funext i; fin_cases i <;> rfl
  have R : n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101101100V,n11101101101V⟩

def n111011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110110110T n1110110111T
theorem n111011011V : n111011011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111011011B := by
  change _ ∧ n1110110110T.valid _ _ (n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110110111T.valid _ _ (n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110110110B := by funext i; fin_cases i <;> rfl
  have R : n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110110V,n1110110111V⟩

def n11101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011010T n111011011T
theorem n11101101V : n11101101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101101B := by
  change _ ∧ n111011010T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011011T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011010B := by funext i; fin_cases i <;> rfl
  have R : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011010V,n111011011V⟩

def n1110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101100T n11101101T
theorem n1110110V : n1110110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110110B := by
  change _ ∧ n11101100T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101100B := by funext i; fin_cases i <;> rfl
  have R : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101100V,n11101101V⟩

def n1110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101110100T n11101110101T
theorem n1110111010V : n1110111010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110111010B := by
  change _ ∧ n11101110100T.valid _ _ (n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101110101T.valid _ _ (n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101110100B := by funext i; fin_cases i <;> rfl
  have R : n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110100V,n11101110101V⟩

def n111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110111010T n1110111011T
theorem n111011101V : n111011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111011101B := by
  change _ ∧ n1110111010T.valid _ _ (n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110111011T.valid _ _ (n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110111010B := by funext i; fin_cases i <;> rfl
  have R : n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110111010V,n1110111011V⟩

def n11101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011100T n111011101T
theorem n11101110V : n11101110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101110B := by
  change _ ∧ n111011100T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011101T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011100B := by funext i; fin_cases i <;> rfl
  have R : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011100V,n111011101V⟩

def n11101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011110T n111011111T
theorem n11101111V : n11101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101111B := by
  change _ ∧ n111011110T.valid _ _ (n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011111T.valid _ _ (n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011110B := by funext i; fin_cases i <;> rfl
  have R : n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011110V,n111011111V⟩

def n1110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101110T n11101111T
theorem n1110111V : n1110111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110111B := by
  change _ ∧ n11101110T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101111T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101110B := by funext i; fin_cases i <;> rfl
  have R : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110V,n11101111V⟩

def n111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110110T n1110111T
theorem n111011V : n111011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111011B := by
  change _ ∧ n1110110T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110111T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110110B := by funext i; fin_cases i <;> rfl
  have R : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110V,n1110111V⟩

def n11101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010T n111011T
theorem n11101V : n11101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11101B := by
  change _ ∧ n111010T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010B := by funext i; fin_cases i <;> rfl
  have R : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010V,n111011V⟩

def n1110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n111110001000100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010001000100T n1111100010001000101T
theorem n111110001000100010V : n111110001000100010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111110001000100010B := by
  change _ ∧ n1111100010001000100T.valid _ _ (n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001000101T.valid _ _ (n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010001000100B := by funext i; fin_cases i <;> rfl
  have R : n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001000100V,n1111100010001000101V⟩

def n11111000100010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000100010T n111110001000100011T
theorem n11111000100010001V : n11111000100010001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11111000100010001B := by
  change _ ∧ n111110001000100010T.valid _ _ (n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000100011T.valid _ _ (n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000100010B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100010V,n111110001000100011V⟩

def n1111100010001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100010000T n11111000100010001T
theorem n1111100010001000V : n1111100010001000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1111100010001000B := by
  change _ ∧ n11111000100010000T.valid _ _ (n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010001T.valid _ _ (n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100010000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010000V,n11111000100010001V⟩

def n11111000100010011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000100110T n111110001000100111T
theorem n11111000100010011V : n11111000100010011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11111000100010011B := by
  change _ ∧ n111110001000100110T.valid _ _ (n11111000100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000100111T.valid _ _ (n11111000100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000100110B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100110V,n111110001000100111V⟩

def n1111100010001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100010010T n11111000100010011T
theorem n1111100010001001V : n1111100010001001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1111100010001001B := by
  change _ ∧ n11111000100010010T.valid _ _ (n1111100010001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010011T.valid _ _ (n1111100010001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100010010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010010V,n11111000100010011V⟩

def n111110001000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010001000T n1111100010001001T
theorem n111110001000100V : n111110001000100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n111110001000100B := by
  change _ ∧ n1111100010001000T.valid _ _ (n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001001T.valid _ _ (n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010001000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001000V,n1111100010001001V⟩

def n1111100010001010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2432,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000100010100010T n11111000100010100011T
theorem n1111100010001010001V : n1111100010001010001T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1111100010001010001B := by
  change _ ∧ n11111000100010100010T.valid _ _ (n1111100010001010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010100011T.valid _ _ (n1111100010001010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000100010100010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000100010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010100010V,n11111000100010100011V⟩

end HTTrees.Section8.CertJ7R4
