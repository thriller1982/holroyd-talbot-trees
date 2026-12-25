module

public import HTTrees.CertJ7R6Split2

@[expose] public section

namespace HTTrees.Section8.CertJ7R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11101101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111011011000T n111011011001T
theorem n11101101100V : n11101101100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11101101100B := by
  change _ ∧ n111011011000T.valid _ _ (n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011011001T.valid _ _ (n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111011011000B := by funext i; fin_cases i <;> rfl
  have R : n11101101100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011011000V,n111011011001V⟩

def n1110110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101101100T n11101101101T
theorem n1110110110V : n1110110110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110110110B := by
  change _ ∧ n11101101100T.valid _ _ (n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101101T.valid _ _ (n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101101100B := by funext i; fin_cases i <;> rfl
  have R : n1110110110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101101100V,n11101101101V⟩

def n1110110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101101110T n11101101111T
theorem n1110110111V : n1110110111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110110111B := by
  change _ ∧ n11101101110T.valid _ _ (n1110110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101111T.valid _ _ (n1110110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101101110B := by funext i; fin_cases i <;> rfl
  have R : n1110110111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101101110V,n11101101111V⟩

def n111011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110110110T n1110110111T
theorem n111011011V : n111011011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111011011B := by
  change _ ∧ n1110110110T.valid _ _ (n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110110111T.valid _ _ (n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110110110B := by funext i; fin_cases i <;> rfl
  have R : n111011011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110110V,n1110110111V⟩

def n11101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011010T n111011011T
theorem n11101101V : n11101101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11101101B := by
  change _ ∧ n111011010T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011011T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011010B := by funext i; fin_cases i <;> rfl
  have R : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011010V,n111011011V⟩

def n1110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101100T n11101101T
theorem n1110110V : n1110110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110110B := by
  change _ ∧ n11101100T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101100B := by funext i; fin_cases i <;> rfl
  have R : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101100V,n11101101V⟩

def n1110111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101110100T n11101110101T
theorem n1110111010V : n1110111010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110111010B := by
  change _ ∧ n11101110100T.valid _ _ (n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101110101T.valid _ _ (n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101110100B := by funext i; fin_cases i <;> rfl
  have R : n1110111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110100V,n11101110101V⟩

def n1110111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101110110T n11101110111T
theorem n1110111011V : n1110111011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110111011B := by
  change _ ∧ n11101110110T.valid _ _ (n1110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101110111T.valid _ _ (n1110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101110110B := by funext i; fin_cases i <;> rfl
  have R : n1110111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110110V,n11101110111V⟩

def n111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110111010T n1110111011T
theorem n111011101V : n111011101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111011101B := by
  change _ ∧ n1110111010T.valid _ _ (n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110111011T.valid _ _ (n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110111010B := by funext i; fin_cases i <;> rfl
  have R : n111011101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110111010V,n1110111011V⟩

def n11101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011100T n111011101T
theorem n11101110V : n11101110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11101110B := by
  change _ ∧ n111011100T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011101T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011100B := by funext i; fin_cases i <;> rfl
  have R : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011100V,n111011101V⟩

def n11101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011110T n111011111T
theorem n11101111V : n11101111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11101111B := by
  change _ ∧ n111011110T.valid _ _ (n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011111T.valid _ _ (n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011110B := by funext i; fin_cases i <;> rfl
  have R : n11101111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011110V,n111011111V⟩

def n1110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101110T n11101111T
theorem n1110111V : n1110111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110111B := by
  change _ ∧ n11101110T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101111T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101110B := by funext i; fin_cases i <;> rfl
  have R : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110V,n11101111V⟩

def n111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110110T n1110111T
theorem n111011V : n111011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111011B := by
  change _ ∧ n1110110T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110111T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110110B := by funext i; fin_cases i <;> rfl
  have R : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110V,n1110111V⟩

def n11101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010T n111011T
theorem n11101V : n11101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11101B := by
  change _ ∧ n111010T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010B := by funext i; fin_cases i <;> rfl
  have R : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010V,n111011V⟩

def n1110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n111110001000101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010001010100T n1111100010001010101T
theorem n111110001000101010V : n111110001000101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001000101010B := by
  change _ ∧ n1111100010001010100T.valid _ _ (n111110001000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001010101T.valid _ _ (n111110001000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010001010100B := by funext i; fin_cases i <;> rfl
  have R : n111110001000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010001010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001010100V,n1111100010001010101V⟩

def n11111000100010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000101010T n111110001000101011T
theorem n11111000100010101V : n11111000100010101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100010101B := by
  change _ ∧ n111110001000101010T.valid _ _ (n11111000100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000101011T.valid _ _ (n11111000100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000101010B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000101010V,n111110001000101011V⟩

def n1111100010001010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100010100T n11111000100010101T
theorem n1111100010001010V : n1111100010001010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010001010B := by
  change _ ∧ n11111000100010100T.valid _ _ (n1111100010001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010101T.valid _ _ (n1111100010001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100010100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010100V,n11111000100010101V⟩

def n11111000100010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2304,2560),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000101110T n111110001000101111T
theorem n11111000100010111V : n11111000100010111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100010111B := by
  change _ ∧ n111110001000101110T.valid _ _ (n11111000100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000101111T.valid _ _ (n11111000100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000101110B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000101110V,n111110001000101111V⟩

def n1111100010001011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100010110T n11111000100010111T
theorem n1111100010001011V : n1111100010001011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010001011B := by
  change _ ∧ n11111000100010110T.valid _ _ (n1111100010001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010111T.valid _ _ (n1111100010001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100010110B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010110V,n11111000100010111V⟩

def n111110001000101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010001010T n1111100010001011T
theorem n111110001000101V : n111110001000101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001000101B := by
  change _ ∧ n1111100010001010T.valid _ _ (n111110001000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001011T.valid _ _ (n111110001000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010001010B := by funext i; fin_cases i <;> rfl
  have R : n111110001000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001010V,n1111100010001011V⟩

def n11111000100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001000100T n111110001000101T
theorem n11111000100010V : n11111000100010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100010B := by
  change _ ∧ n111110001000100T.valid _ _ (n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000101T.valid _ _ (n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001000100B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100V,n111110001000101V⟩

def n1111100010001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100011010T n11111000100011011T
theorem n1111100010001101V : n1111100010001101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010001101B := by
  change _ ∧ n11111000100011010T.valid _ _ (n1111100010001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100011011T.valid _ _ (n1111100010001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100011010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100011010V,n11111000100011011V⟩

def n111110001000110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010001100T n1111100010001101T
theorem n111110001000110V : n111110001000110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001000110B := by
  change _ ∧ n1111100010001100T.valid _ _ (n111110001000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001101T.valid _ _ (n111110001000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010001100B := by funext i; fin_cases i <;> rfl
  have R : n111110001000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001100V,n1111100010001101V⟩

def n1111100010001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100011100T n11111000100011101T
theorem n1111100010001110V : n1111100010001110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010001110B := by
  change _ ∧ n11111000100011100T.valid _ _ (n1111100010001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100011101T.valid _ _ (n1111100010001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100011100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100011100V,n11111000100011101V⟩

def n111110001000111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010001110T n1111100010001111T
theorem n111110001000111V : n111110001000111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001000111B := by
  change _ ∧ n1111100010001110T.valid _ _ (n111110001000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001111T.valid _ _ (n111110001000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010001110B := by funext i; fin_cases i <;> rfl
  have R : n111110001000111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001110V,n1111100010001111V⟩

def n11111000100011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001000110T n111110001000111T
theorem n11111000100011V : n11111000100011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100011B := by
  change _ ∧ n111110001000110T.valid _ _ (n11111000100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000111T.valid _ _ (n11111000100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001000110B := by funext i; fin_cases i <;> rfl
  have R : n11111000100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000110V,n111110001000111V⟩

def n1111100010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000100010T n11111000100011T
theorem n1111100010001V : n1111100010001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010001B := by
  change _ ∧ n11111000100010T.valid _ _ (n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100011T.valid _ _ (n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000100010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010V,n11111000100011V⟩

def n111110001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010000T n1111100010001T
theorem n111110001000V : n111110001000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001000B := by
  change _ ∧ n1111100010000T.valid _ _ (n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001T.valid _ _ (n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010000V,n1111100010001V⟩

def n1111100010011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100110100T n11111000100110101T
theorem n1111100010011010V : n1111100010011010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010011010B := by
  change _ ∧ n11111000100110100T.valid _ _ (n1111100010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100110101T.valid _ _ (n1111100010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100110100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100110100V,n11111000100110101V⟩

def n111110001001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010011010T n1111100010011011T
theorem n111110001001101V : n111110001001101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001001101B := by
  change _ ∧ n1111100010011010T.valid _ _ (n111110001001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010011011T.valid _ _ (n111110001001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010011010B := by funext i; fin_cases i <;> rfl
  have R : n111110001001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010011010V,n1111100010011011V⟩

def n11111000100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001001100T n111110001001101T
theorem n11111000100110V : n11111000100110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100110B := by
  change _ ∧ n111110001001100T.valid _ _ (n11111000100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001001101T.valid _ _ (n11111000100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001001100B := by funext i; fin_cases i <;> rfl
  have R : n11111000100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001001100V,n111110001001101V⟩

def n1111100010011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000100110T n11111000100111T
theorem n1111100010011V : n1111100010011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010011B := by
  change _ ∧ n11111000100110T.valid _ _ (n1111100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100111T.valid _ _ (n1111100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000100110B := by funext i; fin_cases i <;> rfl
  have R : n1111100010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100110V,n11111000100111V⟩

def n111110001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010010T n1111100010011T
theorem n111110001001V : n111110001001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001001B := by
  change _ ∧ n1111100010010T.valid _ _ (n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010011T.valid _ _ (n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010010B := by funext i; fin_cases i <;> rfl
  have R : n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010010V,n1111100010011V⟩

def n11111000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110001000T n111110001001T
theorem n11111000100V : n11111000100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000100B := by
  change _ ∧ n111110001000T.valid _ _ (n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001001T.valid _ _ (n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110001000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000V,n111110001001V⟩

def n1111100010101000001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2688,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101000001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000101010000010T n11111000101010000011T
theorem n1111100010101000001V : n1111100010101000001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101000001B := by
  change _ ∧ n11111000101010000010T.valid _ _ (n1111100010101000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010000011T.valid _ _ (n1111100010101000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000101010000010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000101010000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010000010V,n11111000101010000011V⟩

def n111110001010100000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010100000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010101000000T n1111100010101000001T
theorem n111110001010100000V : n111110001010100000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010100000B := by
  change _ ∧ n1111100010101000000T.valid _ _ (n111110001010100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101000001T.valid _ _ (n111110001010100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010101000000B := by funext i; fin_cases i <;> rfl
  have R : n111110001010100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101000000V,n1111100010101000001V⟩

def n11111000101010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001010100000T n111110001010100001T
theorem n11111000101010000V : n11111000101010000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010000B := by
  change _ ∧ n111110001010100000T.valid _ _ (n11111000101010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010100001T.valid _ _ (n11111000101010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001010100000B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010100000V,n111110001010100001V⟩

def n11111000101010001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2560,2688),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110001010100010000T n111110001010100010001T
theorem n11111000101010001000V : n11111000101010001000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010001000B := by
  change _ ∧ n111110001010100010000T.valid _ _ (n11111000101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010100010001T.valid _ _ (n11111000101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110001010100010000B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110001010100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010100010000V,n111110001010100010001V⟩

def n1111100010101000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2560,2688),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000101010001000T n11111000101010001001T
theorem n1111100010101000100V : n1111100010101000100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101000100B := by
  change _ ∧ n11111000101010001000T.valid _ _ (n1111100010101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010001001T.valid _ _ (n1111100010101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000101010001000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000101010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010001000V,n11111000101010001001V⟩

def n1111100010101000101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2688,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101000101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000101010001010T n11111000101010001011T
theorem n1111100010101000101V : n1111100010101000101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101000101B := by
  change _ ∧ n11111000101010001010T.valid _ _ (n1111100010101000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010001011T.valid _ _ (n1111100010101000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000101010001010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000101010001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010001010V,n11111000101010001011V⟩

def n111110001010100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010101000100T n1111100010101000101T
theorem n111110001010100010V : n111110001010100010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010100010B := by
  change _ ∧ n1111100010101000100T.valid _ _ (n111110001010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101000101T.valid _ _ (n111110001010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010101000100B := by funext i; fin_cases i <;> rfl
  have R : n111110001010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101000100V,n1111100010101000101V⟩

def n11111000101010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001010100010T n111110001010100011T
theorem n11111000101010001V : n11111000101010001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010001B := by
  change _ ∧ n111110001010100010T.valid _ _ (n11111000101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010100011T.valid _ _ (n11111000101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001010100010B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010100010V,n111110001010100011V⟩

def n1111100010101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000101010000T n11111000101010001T
theorem n1111100010101000V : n1111100010101000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101000B := by
  change _ ∧ n11111000101010000T.valid _ _ (n1111100010101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010001T.valid _ _ (n1111100010101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000101010000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010000V,n11111000101010001V⟩

def n11111000101010010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2560,2816),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001010100100T n111110001010100101T
theorem n11111000101010010V : n11111000101010010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010010B := by
  change _ ∧ n111110001010100100T.valid _ _ (n11111000101010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010100101T.valid _ _ (n11111000101010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001010100100B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001010100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010100100V,n111110001010100101V⟩

def n1111100010101001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000101010010T n11111000101010011T
theorem n1111100010101001V : n1111100010101001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101001B := by
  change _ ∧ n11111000101010010T.valid _ _ (n1111100010101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010011T.valid _ _ (n1111100010101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000101010010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000101010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010010V,n11111000101010011V⟩

def n111110001010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,2816),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010101000T n1111100010101001T
theorem n111110001010100V : n111110001010100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010100B := by
  change _ ∧ n1111100010101000T.valid _ _ (n111110001010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101001T.valid _ _ (n111110001010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010101000B := by funext i; fin_cases i <;> rfl
  have R : n111110001010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101000V,n1111100010101001V⟩

def n1111100010101010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2816,2944),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101010000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000101010100000T n11111000101010100001T
theorem n1111100010101010000V : n1111100010101010000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101010000B := by
  change _ ∧ n11111000101010100000T.valid _ _ (n1111100010101010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010100001T.valid _ _ (n1111100010101010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000101010100000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000101010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010100000V,n11111000101010100001V⟩

def n111110001010101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010101000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010101010000T n1111100010101010001T
theorem n111110001010101000V : n111110001010101000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010101000B := by
  change _ ∧ n1111100010101010000T.valid _ _ (n111110001010101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101010001T.valid _ _ (n111110001010101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010101010000B := by funext i; fin_cases i <;> rfl
  have R : n111110001010101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101010000V,n1111100010101010001V⟩

def n11111000101010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001010101000T n111110001010101001T
theorem n11111000101010100V : n11111000101010100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010100B := by
  change _ ∧ n111110001010101000T.valid _ _ (n11111000101010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010101001T.valid _ _ (n11111000101010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001010101000B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010101000V,n111110001010101001V⟩

def n1111100010101010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2816,2944),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101010100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000101010101000T n11111000101010101001T
theorem n1111100010101010100V : n1111100010101010100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101010100B := by
  change _ ∧ n11111000101010101000T.valid _ _ (n1111100010101010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010101001T.valid _ _ (n1111100010101010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000101010101000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000101010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010101000V,n11111000101010101001V⟩

def n111110001010101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010101010100T n1111100010101010101T
theorem n111110001010101010V : n111110001010101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010101010B := by
  change _ ∧ n1111100010101010100T.valid _ _ (n111110001010101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101010101T.valid _ _ (n111110001010101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010101010100B := by funext i; fin_cases i <;> rfl
  have R : n111110001010101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101010100V,n1111100010101010101V⟩

def n11111000101010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001010101010T n111110001010101011T
theorem n11111000101010101V : n11111000101010101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010101B := by
  change _ ∧ n111110001010101010T.valid _ _ (n11111000101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010101011T.valid _ _ (n11111000101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001010101010B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010101010V,n111110001010101011V⟩

def n1111100010101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000101010100T n11111000101010101T
theorem n1111100010101010V : n1111100010101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101010B := by
  change _ ∧ n11111000101010100T.valid _ _ (n1111100010101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101010101T.valid _ _ (n1111100010101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000101010100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010100V,n11111000101010101V⟩

def n111110001010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2816,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010101010T n1111100010101011T
theorem n111110001010101V : n111110001010101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010101B := by
  change _ ∧ n1111100010101010T.valid _ _ (n111110001010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101011T.valid _ _ (n111110001010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010101010B := by funext i; fin_cases i <;> rfl
  have R : n111110001010101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010101010V,n1111100010101011V⟩

def n11111000101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001010100T n111110001010101T
theorem n11111000101010V : n11111000101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101010B := by
  change _ ∧ n111110001010100T.valid _ _ (n11111000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010101T.valid _ _ (n11111000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001010100B := by funext i; fin_cases i <;> rfl
  have R : n11111000101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010100V,n111110001010101V⟩

def n1111100010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000101010T n11111000101011T
theorem n1111100010101V : n1111100010101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010101B := by
  change _ ∧ n11111000101010T.valid _ _ (n1111100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101011T.valid _ _ (n1111100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000101010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101010V,n11111000101011V⟩

def n111110001010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010100T n1111100010101T
theorem n111110001010V : n111110001010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001010B := by
  change _ ∧ n1111100010100T.valid _ _ (n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101T.valid _ _ (n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010100B := by funext i; fin_cases i <;> rfl
  have R : n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010100V,n1111100010101V⟩

def n11111000101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001011100T n111110001011101T
theorem n11111000101110V : n11111000101110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101110B := by
  change _ ∧ n111110001011100T.valid _ _ (n11111000101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001011101T.valid _ _ (n11111000101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001011100B := by funext i; fin_cases i <;> rfl
  have R : n11111000101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001011100V,n111110001011101V⟩

def n1111100010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000101110T n11111000101111T
theorem n1111100010111V : n1111100010111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010111B := by
  change _ ∧ n11111000101110T.valid _ _ (n1111100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101111T.valid _ _ (n1111100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000101110B := by funext i; fin_cases i <;> rfl
  have R : n1111100010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101110V,n11111000101111V⟩

def n111110001011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010110T n1111100010111T
theorem n111110001011V : n111110001011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001011B := by
  change _ ∧ n1111100010110T.valid _ _ (n111110001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010111T.valid _ _ (n111110001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010110B := by funext i; fin_cases i <;> rfl
  have R : n111110001011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010110V,n1111100010111V⟩

def n11111000101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110001010T n111110001011T
theorem n11111000101V : n11111000101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000101B := by
  change _ ∧ n111110001010T.valid _ _ (n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001011T.valid _ _ (n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110001010B := by funext i; fin_cases i <;> rfl
  have R : n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010V,n111110001011V⟩

def n1111100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111000100T n11111000101T
theorem n1111100010V : n1111100010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100010B := by
  change _ ∧ n11111000100T.valid _ _ (n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101T.valid _ _ (n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111000100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100V,n11111000101V⟩

def n11111000110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,2816),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000110010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001100100T n111110001100101T
theorem n11111000110010V : n11111000110010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000110010B := by
  change _ ∧ n111110001100100T.valid _ _ (n11111000110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001100101T.valid _ _ (n11111000110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001100100B := by funext i; fin_cases i <;> rfl
  have R : n11111000110010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001100100V,n111110001100101V⟩

def n1111100011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2560,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000110010T n11111000110011T
theorem n1111100011001V : n1111100011001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100011001B := by
  change _ ∧ n11111000110010T.valid _ _ (n1111100011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000110011T.valid _ _ (n1111100011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000110010B := by funext i; fin_cases i <;> rfl
  have R : n1111100011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000110010V,n11111000110011V⟩

def n111110001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100011000T n1111100011001T
theorem n111110001100V : n111110001100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001100B := by
  change _ ∧ n1111100011000T.valid _ _ (n111110001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100011001T.valid _ _ (n111110001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100011000B := by funext i; fin_cases i <;> rfl
  have R : n111110001100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100011000V,n1111100011001V⟩

def n111110001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100011010T n1111100011011T
theorem n111110001101V : n111110001101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001101B := by
  change _ ∧ n1111100011010T.valid _ _ (n111110001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100011011T.valid _ _ (n111110001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100011010B := by funext i; fin_cases i <;> rfl
  have R : n111110001101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100011010V,n1111100011011V⟩

def n11111000110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110001100T n111110001101T
theorem n11111000110V : n11111000110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000110B := by
  change _ ∧ n111110001100T.valid _ _ (n11111000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001101T.valid _ _ (n11111000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110001100B := by funext i; fin_cases i <;> rfl
  have R : n11111000110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001100V,n111110001101V⟩

def n1111100011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111000110T n11111000111T
theorem n1111100011V : n1111100011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100011B := by
  change _ ∧ n11111000110T.valid _ _ (n1111100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000111T.valid _ _ (n1111100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111000110B := by funext i; fin_cases i <;> rfl
  have R : n1111100011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000110V,n11111000111V⟩

def n111110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1111100010T n1111100011T
theorem n111110001V : n111110001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110001B := by
  change _ ∧ n1111100010T.valid _ _ (n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100011T.valid _ _ (n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1111100010B := by funext i; fin_cases i <;> rfl
  have R : n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1111100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010V,n1111100011V⟩

def n11111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110000T n111110001T
theorem n11111000V : n11111000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111000B := by
  change _ ∧ n111110000T.valid _ _ (n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001T.valid _ _ (n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110000B := by funext i; fin_cases i <;> rfl
  have R : n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110000V,n111110001V⟩

def n11111001100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110011000100T n111110011000101T
theorem n11111001100010V : n11111001100010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111001100010B := by
  change _ ∧ n111110011000100T.valid _ _ (n11111001100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011000101T.valid _ _ (n11111001100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110011000100B := by funext i; fin_cases i <;> rfl
  have R : n11111001100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110011000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110011000100V,n111110011000101V⟩

def n1111100110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111001100010T n11111001100011T
theorem n1111100110001V : n1111100110001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100110001B := by
  change _ ∧ n11111001100010T.valid _ _ (n1111100110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111001100011T.valid _ _ (n1111100110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111001100010B := by funext i; fin_cases i <;> rfl
  have R : n1111100110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111001100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111001100010V,n11111001100011V⟩

def n111110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100110000T n1111100110001T
theorem n111110011000V : n111110011000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110011000B := by
  change _ ∧ n1111100110000T.valid _ _ (n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100110001T.valid _ _ (n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100110000B := by funext i; fin_cases i <;> rfl
  have R : n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110000V,n1111100110001V⟩

def n111110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100110010T n1111100110011T
theorem n111110011001V : n111110011001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110011001B := by
  change _ ∧ n1111100110010T.valid _ _ (n111110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100110011T.valid _ _ (n111110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100110010B := by funext i; fin_cases i <;> rfl
  have R : n111110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110010V,n1111100110011V⟩

def n11111001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110011000T n111110011001T
theorem n11111001100V : n11111001100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111001100B := by
  change _ ∧ n111110011000T.valid _ _ (n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011001T.valid _ _ (n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110011000B := by funext i; fin_cases i <;> rfl
  have R : n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110011000V,n111110011001V⟩

def n111110011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100110100T n1111100110101T
theorem n111110011010V : n111110011010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110011010B := by
  change _ ∧ n1111100110100T.valid _ _ (n111110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100110101T.valid _ _ (n111110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100110100B := by funext i; fin_cases i <;> rfl
  have R : n111110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110100V,n1111100110101V⟩

def n11111001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110011010T n111110011011T
theorem n11111001101V : n11111001101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111001101B := by
  change _ ∧ n111110011010T.valid _ _ (n11111001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011011T.valid _ _ (n11111001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110011010B := by funext i; fin_cases i <;> rfl
  have R : n11111001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110011010V,n111110011011V⟩

def n1111100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111001100T n11111001101T
theorem n1111100110V : n1111100110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100110B := by
  change _ ∧ n11111001100T.valid _ _ (n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111001101T.valid _ _ (n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111001100B := by funext i; fin_cases i <;> rfl
  have R : n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111001100V,n11111001101V⟩

def n111110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1111100110T n1111100111T
theorem n111110011V : n111110011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110011B := by
  change _ ∧ n1111100110T.valid _ _ (n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100111T.valid _ _ (n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1111100110B := by funext i; fin_cases i <;> rfl
  have R : n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1111100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110V,n1111100111V⟩

def n11111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110010T n111110011T
theorem n11111001V : n11111001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111001B := by
  change _ ∧ n111110010T.valid _ _ (n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011T.valid _ _ (n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110010B := by funext i; fin_cases i <;> rfl
  have R : n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110010V,n111110011V⟩

def n1111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000T n11111001T
theorem n1111100V : n1111100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111100B := by
  change _ ∧ n11111000T.valid _ _ (n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111001T.valid _ _ (n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000B := by funext i; fin_cases i <;> rfl
  have R : n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000V,n11111001V⟩

def n1111101010001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(3072,3328),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111010100010000T n11111010100010001T
theorem n1111101010001000V : n1111101010001000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101010001000B := by
  change _ ∧ n11111010100010000T.valid _ _ (n1111101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111010100010001T.valid _ _ (n1111101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111010100010000B := by funext i; fin_cases i <;> rfl
  have R : n1111101010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111010100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111010100010000V,n11111010100010001V⟩

def n111110101000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(3072,3328),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111101010001000T n1111101010001001T
theorem n111110101000100V : n111110101000100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110101000100B := by
  change _ ∧ n1111101010001000T.valid _ _ (n111110101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111101010001001T.valid _ _ (n111110101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111101010001000B := by funext i; fin_cases i <;> rfl
  have R : n111110101000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111101010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111101010001000V,n1111101010001001V⟩

def n11111010100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110101000100T n111110101000101T
theorem n11111010100010V : n11111010100010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111010100010B := by
  change _ ∧ n111110101000100T.valid _ _ (n11111010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110101000101T.valid _ _ (n11111010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110101000100B := by funext i; fin_cases i <;> rfl
  have R : n11111010100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110101000100V,n111110101000101V⟩

def n1111101010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111010100010T n11111010100011T
theorem n1111101010001V : n1111101010001T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101010001B := by
  change _ ∧ n11111010100010T.valid _ _ (n1111101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111010100011T.valid _ _ (n1111101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111010100010B := by funext i; fin_cases i <;> rfl
  have R : n1111101010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111010100010V,n11111010100011V⟩

def n111110101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111101010000T n1111101010001T
theorem n111110101000V : n111110101000T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110101000B := by
  change _ ∧ n1111101010000T.valid _ _ (n111110101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111101010001T.valid _ _ (n111110101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111101010000B := by funext i; fin_cases i <;> rfl
  have R : n111110101000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111101010000V,n1111101010001V⟩

def n11111010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110101000T n111110101001T
theorem n11111010100V : n11111010100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111010100B := by
  change _ ∧ n111110101000T.valid _ _ (n11111010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110101001T.valid _ _ (n11111010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110101000B := by funext i; fin_cases i <;> rfl
  have R : n11111010100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110101000V,n111110101001V⟩

def n1111101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111010100T n11111010101T
theorem n1111101010V : n1111101010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101010B := by
  change _ ∧ n11111010100T.valid _ _ (n1111101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111010101T.valid _ _ (n1111101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111010100B := by funext i; fin_cases i <;> rfl
  have R : n1111101010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111010100V,n11111010101V⟩

def n111110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1111101010T n1111101011T
theorem n111110101V : n111110101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110101B := by
  change _ ∧ n1111101010T.valid _ _ (n111110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111101011T.valid _ _ (n111110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1111101010B := by funext i; fin_cases i <;> rfl
  have R : n111110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1111101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111101010V,n1111101011V⟩

def n11111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110100T n111110101T
theorem n11111010V : n11111010T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111010B := by
  change _ ∧ n111110100T.valid _ _ (n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110101T.valid _ _ (n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110100B := by funext i; fin_cases i <;> rfl
  have R : n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110100V,n111110101V⟩

def n11111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110110T n111110111T
theorem n11111011V : n11111011T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111011B := by
  change _ ∧ n111110110T.valid _ _ (n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110111T.valid _ _ (n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110110B := by funext i; fin_cases i <;> rfl
  have R : n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110110V,n111110111V⟩

def n1111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111010T n11111011T
theorem n1111101V : n1111101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111101B := by
  change _ ∧ n11111010T.valid _ _ (n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111011T.valid _ _ (n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111010B := by funext i; fin_cases i <;> rfl
  have R : n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111010V,n11111011V⟩

def n111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100T n1111101T
theorem n111110V : n111110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111110B := by
  change _ ∧ n1111100T.valid _ _ (n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111101T.valid _ _ (n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100B := by funext i; fin_cases i <;> rfl
  have R : n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100V,n1111101V⟩

def n11111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111111000T n111111001T
theorem n11111100V : n11111100T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111100B := by
  change _ ∧ n111111000T.valid _ _ (n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111111001T.valid _ _ (n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111111000B := by funext i; fin_cases i <;> rfl
  have R : n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111111000V,n111111001V⟩

def n11111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111111010T n111111011T
theorem n11111101V : n11111101T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111101B := by
  change _ ∧ n111111010T.valid _ _ (n11111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111111011T.valid _ _ (n11111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111111010B := by funext i; fin_cases i <;> rfl
  have R : n11111101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111111010V,n111111011V⟩

def n1111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111100T n11111101T
theorem n1111110V : n1111110T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111110B := by
  change _ ∧ n11111100T.valid _ _ (n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111101T.valid _ _ (n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111100B := by funext i; fin_cases i <;> rfl
  have R : n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111100V,n11111101V⟩

def n111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111110T n1111111T
theorem n111111V : n111111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111111B := by
  change _ ∧ n1111110T.valid _ _ (n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111111T.valid _ _ (n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111110B := by funext i; fin_cases i <;> rfl
  have R : n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111110V,n1111111V⟩

def n11111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110T n111111T
theorem n11111V : n11111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11111B := by
  change _ ∧ n111110T.valid _ _ (n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111111T.valid _ _ (n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110B := by funext i; fin_cases i <;> rfl
  have R : n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110V,n111111V⟩

def n1111B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11110T n11111T
theorem n1111V : n1111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111B := by
  change _ ∧ n11110T.valid _ _ (n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111T.valid _ _ (n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11110B := by funext i; fin_cases i <;> rfl
  have R : n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110V,n11111V⟩

def n111B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

def n1B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10T n11T
theorem n1V : n1T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1B := by
  change _ ∧ n10T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10B := by funext i; fin_cases i <;> rfl
  have R : n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10V,n11V⟩

def nRootB : GridBox (Fin System.j7.ncut) := fun i => (#[(0,4096),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def nRootT : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n0T n1T
theorem nRootV : nRootT.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) nRootB := by
  change _ ∧ n0T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n0B := by funext i; fin_cases i <;> rfl
  have R : nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n0V,n1V⟩

theorem verified : nRootT.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) (unitGrid System.j7) := by
  have E : unitGrid System.j7 = nRootB := by funext i; fin_cases i <;> rfl
  rw [E]
  exact nRootV

#print axioms verified

end HTTrees.Section8.CertJ7R6
