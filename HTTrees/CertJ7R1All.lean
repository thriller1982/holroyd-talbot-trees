module

public import HTTrees.CertJ7R1Split2

@[expose] public section

namespace HTTrees.Section8.CertJ7R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1110100110010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100100010T n11101001100100011T
theorem n1110100110010001V : n1110100110010001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110010001B := by
  change _ ∧ n11101001100100010T.valid _ _ (n1110100110010001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100100011T.valid _ _ (n1110100110010001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110010001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100100010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110010001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100100010V,n11101001100100011V⟩

def n111010011001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110010000T n1110100110010001T
theorem n111010011001000V : n111010011001000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001000B := by
  change _ ∧ n1110100110010000T.valid _ _ (n111010011001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110010001T.valid _ _ (n111010011001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110010000B := by funext i; fin_cases i <;> rfl
  have R : n111010011001000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010000V,n1110100110010001V⟩

def n1110100110010010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110010010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100100100T n11101001100100101T
theorem n1110100110010010V : n1110100110010010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110010010B := by
  change _ ∧ n11101001100100100T.valid _ _ (n1110100110010010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100100101T.valid _ _ (n1110100110010010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110010010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100100100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110010010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100100100V,n11101001100100101V⟩

def n111010011001001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(2048,2176),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110010011100T n1110100110010011101T
theorem n111010011001001110V : n111010011001001110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001001110B := by
  change _ ∧ n1110100110010011100T.valid _ _ (n111010011001001110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110010011101T.valid _ _ (n111010011001001110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001001110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110010011100B := by funext i; fin_cases i <;> rfl
  have R : n111010011001001110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110010011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010011100V,n1110100110010011101V⟩

def n11101001100100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001001110T n111010011001001111T
theorem n11101001100100111V : n11101001100100111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100100111B := by
  change _ ∧ n111010011001001110T.valid _ _ (n11101001100100111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001001111T.valid _ _ (n11101001100100111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100100111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001001110B := by funext i; fin_cases i <;> rfl
  have R : n11101001100100111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001001110V,n111010011001001111V⟩

def n1110100110010011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110010011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100100110T n11101001100100111T
theorem n1110100110010011V : n1110100110010011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110010011B := by
  change _ ∧ n11101001100100110T.valid _ _ (n1110100110010011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100100111T.valid _ _ (n1110100110010011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110010011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100100110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110010011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100100110V,n11101001100100111V⟩

def n111010011001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110010010T n1110100110010011T
theorem n111010011001001V : n111010011001001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001001B := by
  change _ ∧ n1110100110010010T.valid _ _ (n111010011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110010011T.valid _ _ (n111010011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110010010B := by funext i; fin_cases i <;> rfl
  have R : n111010011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010010V,n1110100110010011V⟩

def n11101001100100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011001000T n111010011001001T
theorem n11101001100100V : n11101001100100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100100B := by
  change _ ∧ n111010011001000T.valid _ _ (n11101001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001001T.valid _ _ (n11101001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011001000B := by funext i; fin_cases i <;> rfl
  have R : n11101001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001000V,n111010011001001V⟩

def n1110100110010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2304,2560),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100101010T n11101001100101011T
theorem n1110100110010101V : n1110100110010101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110010101B := by
  change _ ∧ n11101001100101010T.valid _ _ (n1110100110010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100101011T.valid _ _ (n1110100110010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100101010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110010101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100101010V,n11101001100101011V⟩

def n111010011001010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2304,2560),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110010100T n1110100110010101T
theorem n111010011001010V : n111010011001010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001010B := by
  change _ ∧ n1110100110010100T.valid _ _ (n111010011001010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110010101T.valid _ _ (n111010011001010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110010100B := by funext i; fin_cases i <;> rfl
  have R : n111010011001010B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010100V,n1110100110010101V⟩

def n11101001100101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2304,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011001010T n111010011001011T
theorem n11101001100101V : n11101001100101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100101B := by
  change _ ∧ n111010011001010T.valid _ _ (n11101001100101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001011T.valid _ _ (n11101001100101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011001010B := by funext i; fin_cases i <;> rfl
  have R : n11101001100101B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001010V,n111010011001011V⟩

def n1110100110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001100100T n11101001100101T
theorem n1110100110010V : n1110100110010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110010B := by
  change _ ∧ n11101001100100T.valid _ _ (n1110100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100101T.valid _ _ (n1110100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001100100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100100V,n11101001100101V⟩

def n1110100110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110000T n11101001100110001T
theorem n1110100110011000V : n1110100110011000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011000B := by
  change _ ∧ n11101001100110000T.valid _ _ (n1110100110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110001T.valid _ _ (n1110100110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110000V,n11101001100110001V⟩

def n1110100110011001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2176,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011001001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001100110010010T n11101001100110010011T
theorem n1110100110011001001V : n1110100110011001001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011001001B := by
  change _ ∧ n11101001100110010010T.valid _ _ (n1110100110011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110010011T.valid _ _ (n1110100110011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001100110010010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011001001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001100110010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110010010V,n11101001100110010011V⟩

def n111010011001100100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001100100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110011001000T n1110100110011001001T
theorem n111010011001100100V : n111010011001100100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001100100B := by
  change _ ∧ n1110100110011001000T.valid _ _ (n111010011001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011001001T.valid _ _ (n111010011001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110011001000B := by funext i; fin_cases i <;> rfl
  have R : n111010011001100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110011001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011001000V,n1110100110011001001V⟩

def n11101001100110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001100100T n111010011001100101T
theorem n11101001100110010V : n11101001100110010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100110010B := by
  change _ ∧ n111010011001100100T.valid _ _ (n11101001100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001100101T.valid _ _ (n11101001100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001100100B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100100V,n111010011001100101V⟩

def n111010011001100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(4032,4096),(2048,2176),(2048,2176),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110100110011001100110T n1110100110011001100111T
theorem n111010011001100110011V : n111010011001100110011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001100110011B := by
  change _ ∧ n1110100110011001100110T.valid _ _ (n111010011001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011001100111T.valid _ _ (n111010011001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110100110011001100110B := by funext i; fin_cases i <;> rfl
  have R : n111010011001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110100110011001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011001100110V,n1110100110011001100111V⟩

def n11101001100110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2176),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010011001100110010T n111010011001100110011T
theorem n11101001100110011001V : n11101001100110011001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100110011001B := by
  change _ ∧ n111010011001100110010T.valid _ _ (n11101001100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001100110011T.valid _ _ (n11101001100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010011001100110010B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010011001100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100110010V,n111010011001100110011V⟩

def n1110100110011001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2176),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101001100110011000T n11101001100110011001T
theorem n1110100110011001100V : n1110100110011001100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011001100B := by
  change _ ∧ n11101001100110011000T.valid _ _ (n1110100110011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110011001T.valid _ _ (n1110100110011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101001100110011000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001100110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110011000V,n11101001100110011001V⟩

def n111010011001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100110011001100T n1110100110011001101T
theorem n111010011001100110V : n111010011001100110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001100110B := by
  change _ ∧ n1110100110011001100T.valid _ _ (n111010011001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011001101T.valid _ _ (n111010011001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100110011001100B := by funext i; fin_cases i <;> rfl
  have R : n111010011001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110100110011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011001100V,n1110100110011001101V⟩

def n11101001100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010011001100110T n111010011001100111T
theorem n11101001100110011V : n11101001100110011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100110011B := by
  change _ ∧ n111010011001100110T.valid _ _ (n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001100111T.valid _ _ (n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010011001100110B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111010011001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100110V,n111010011001100111V⟩

def n1110100110011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110010T n11101001100110011T
theorem n1110100110011001V : n1110100110011001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011001B := by
  change _ ∧ n11101001100110010T.valid _ _ (n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110011T.valid _ _ (n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110010V,n11101001100110011V⟩

def n111010011001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011000T n1110100110011001T
theorem n111010011001100V : n111010011001100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001100B := by
  change _ ∧ n1110100110011000T.valid _ _ (n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011001T.valid _ _ (n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011000B := by funext i; fin_cases i <;> rfl
  have R : n111010011001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011000V,n1110100110011001V⟩

def n1110100110011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110100T n11101001100110101T
theorem n1110100110011010V : n1110100110011010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011010B := by
  change _ ∧ n11101001100110100T.valid _ _ (n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110101T.valid _ _ (n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110100V,n11101001100110101V⟩

def n1110100110011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001100110110T n11101001100110111T
theorem n1110100110011011V : n1110100110011011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011011B := by
  change _ ∧ n11101001100110110T.valid _ _ (n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100110111T.valid _ _ (n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001100110110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110110V,n11101001100110111V⟩

def n111010011001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110011010T n1110100110011011T
theorem n111010011001101V : n111010011001101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001101B := by
  change _ ∧ n1110100110011010T.valid _ _ (n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011011T.valid _ _ (n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110011010B := by funext i; fin_cases i <;> rfl
  have R : n111010011001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110011010V,n1110100110011011V⟩

def n11101001100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011001100T n111010011001101T
theorem n11101001100110V : n11101001100110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100110B := by
  change _ ∧ n111010011001100T.valid _ _ (n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001101T.valid _ _ (n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011001100B := by funext i; fin_cases i <;> rfl
  have R : n11101001100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011001100V,n111010011001101V⟩

def n1110100110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001100110T n11101001100111T
theorem n1110100110011V : n1110100110011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110011B := by
  change _ ∧ n11101001100110T.valid _ _ (n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001100111T.valid _ _ (n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001100110B := by funext i; fin_cases i <;> rfl
  have R : n1110100110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100110V,n11101001100111V⟩

def n111010011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110010T n1110100110011T
theorem n111010011001V : n111010011001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011001B := by
  change _ ∧ n1110100110010T.valid _ _ (n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110011T.valid _ _ (n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110010B := by funext i; fin_cases i <;> rfl
  have R : n111010011001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110010V,n1110100110011V⟩

def n11101001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011000T n111010011001T
theorem n11101001100V : n11101001100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001100B := by
  change _ ∧ n111010011000T.valid _ _ (n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011001T.valid _ _ (n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011000B := by funext i; fin_cases i <;> rfl
  have R : n11101001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011000V,n111010011001V⟩

def n111010011010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,2816),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011010000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110100000T n1110100110100001T
theorem n111010011010000V : n111010011010000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011010000B := by
  change _ ∧ n1110100110100000T.valid _ _ (n111010011010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110100001T.valid _ _ (n111010011010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110100000B := by funext i; fin_cases i <;> rfl
  have R : n111010011010000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110100000V,n1110100110100001V⟩

def n111010011010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2816,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110100010T n1110100110100011T
theorem n111010011010001V : n111010011010001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011010001B := by
  change _ ∧ n1110100110100010T.valid _ _ (n111010011010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110100011T.valid _ _ (n111010011010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110100010B := by funext i; fin_cases i <;> rfl
  have R : n111010011010001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110100010V,n1110100110100011V⟩

def n11101001101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011010000T n111010011010001T
theorem n11101001101000V : n11101001101000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001101000B := by
  change _ ∧ n111010011010000T.valid _ _ (n11101001101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011010001T.valid _ _ (n11101001101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011010000B := by funext i; fin_cases i <;> rfl
  have R : n11101001101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011010000V,n111010011010001V⟩

def n1110100110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001101000T n11101001101001T
theorem n1110100110100V : n1110100110100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110100B := by
  change _ ∧ n11101001101000T.valid _ _ (n1110100110100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101001T.valid _ _ (n1110100110100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001101000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101000V,n11101001101001V⟩

def n1110100110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001101010T n11101001101011T
theorem n1110100110101V : n1110100110101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110101B := by
  change _ ∧ n11101001101010T.valid _ _ (n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101011T.valid _ _ (n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001101010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101010V,n11101001101011V⟩

def n111010011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110100T n1110100110101T
theorem n111010011010V : n111010011010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011010B := by
  change _ ∧ n1110100110100T.valid _ _ (n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110101T.valid _ _ (n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110100B := by funext i; fin_cases i <;> rfl
  have R : n111010011010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110100V,n1110100110101V⟩

def n1110100110110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,2816),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110110000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001101100000T n11101001101100001T
theorem n1110100110110000V : n1110100110110000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110110000B := by
  change _ ∧ n11101001101100000T.valid _ _ (n1110100110110000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101100001T.valid _ _ (n1110100110110000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110110000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001101100000B := by funext i; fin_cases i <;> rfl
  have R : n1110100110110000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001101100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101100000V,n11101001101100001V⟩

def n1110100110110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110110001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11101001101100010T n11101001101100011T
theorem n1110100110110001V : n1110100110110001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110110001B := by
  change _ ∧ n11101001101100010T.valid _ _ (n1110100110110001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101100011T.valid _ _ (n1110100110110001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110110001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11101001101100010B := by funext i; fin_cases i <;> rfl
  have R : n1110100110110001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101001101100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101100010V,n11101001101100011V⟩

def n111010011011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110110000T n1110100110110001T
theorem n111010011011000V : n111010011011000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011011000B := by
  change _ ∧ n1110100110110000T.valid _ _ (n111010011011000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110110001T.valid _ _ (n111010011011000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110110000B := by funext i; fin_cases i <;> rfl
  have R : n111010011011000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110110000V,n1110100110110001V⟩

def n111010011011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110100110110010T n1110100110110011T
theorem n111010011011001V : n111010011011001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011011001B := by
  change _ ∧ n1110100110110010T.valid _ _ (n111010011011001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110110011T.valid _ _ (n111010011011001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110100110110010B := by funext i; fin_cases i <;> rfl
  have R : n111010011011001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1110100110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110110010V,n1110100110110011V⟩

def n11101001101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111010011011000T n111010011011001T
theorem n11101001101100V : n11101001101100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001101100B := by
  change _ ∧ n111010011011000T.valid _ _ (n11101001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011001T.valid _ _ (n11101001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111010011011000B := by funext i; fin_cases i <;> rfl
  have R : n11101001101100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111010011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011011000V,n111010011011001V⟩

def n1110100110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101001101100T n11101001101101T
theorem n1110100110110V : n1110100110110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110110B := by
  change _ ∧ n11101001101100T.valid _ _ (n1110100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101101T.valid _ _ (n1110100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101001101100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110110B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101001101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001101100V,n11101001101101V⟩

def n111010011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100110110T n1110100110111T
theorem n111010011011V : n111010011011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011011B := by
  change _ ∧ n1110100110110T.valid _ _ (n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100110111T.valid _ _ (n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100110110B := by funext i; fin_cases i <;> rfl
  have R : n111010011011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110110V,n1110100110111V⟩

def n11101001101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011010T n111010011011T
theorem n11101001101V : n11101001101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001101B := by
  change _ ∧ n111010011010T.valid _ _ (n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011011T.valid _ _ (n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011010B := by funext i; fin_cases i <;> rfl
  have R : n11101001101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011010V,n111010011011V⟩

def n1110100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101001100T n11101001101T
theorem n1110100110V : n1110100110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100110B := by
  change _ ∧ n11101001100T.valid _ _ (n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001101T.valid _ _ (n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101001100B := by funext i; fin_cases i <;> rfl
  have R : n1110100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001100V,n11101001101V⟩

def n111010011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110100111000T n1110100111001T
theorem n111010011100V : n111010011100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011100B := by
  change _ ∧ n1110100111000T.valid _ _ (n111010011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111001T.valid _ _ (n111010011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110100111000B := by funext i; fin_cases i <;> rfl
  have R : n111010011100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110100111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100111000V,n1110100111001V⟩

def n11101001110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,2560),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010011100T n111010011101T
theorem n11101001110V : n11101001110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001110B := by
  change _ ∧ n111010011100T.valid _ _ (n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011101T.valid _ _ (n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010011100B := by funext i; fin_cases i <;> rfl
  have R : n11101001110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010011100V,n111010011101V⟩

def n1110100111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101001110T n11101001111T
theorem n1110100111V : n1110100111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100111B := by
  change _ ∧ n11101001110T.valid _ _ (n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001111T.valid _ _ (n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101001110B := by funext i; fin_cases i <;> rfl
  have R : n1110100111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101001110V,n11101001111V⟩

def n111010011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110100110T n1110100111T
theorem n111010011V : n111010011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010011B := by
  change _ ∧ n1110100110T.valid _ _ (n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110100111T.valid _ _ (n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110100110B := by funext i; fin_cases i <;> rfl
  have R : n111010011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100110V,n1110100111V⟩

def n11101001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010010T n111010011T
theorem n11101001V : n11101001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101001B := by
  change _ ∧ n111010010T.valid _ _ (n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010011T.valid _ _ (n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010010B := by funext i; fin_cases i <;> rfl
  have R : n11101001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010010V,n111010011V⟩

def n1110100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101000T n11101001T
theorem n1110100V : n1110100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110100B := by
  change _ ∧ n11101000T.valid _ _ (n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101001T.valid _ _ (n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101000B := by funext i; fin_cases i <;> rfl
  have R : n1110100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101000V,n11101001V⟩

def n11101010110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,3584),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101010110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010101100T n111010101101T
theorem n11101010110V : n11101010110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101010110B := by
  change _ ∧ n111010101100T.valid _ _ (n11101010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010101101T.valid _ _ (n11101010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010101100B := by funext i; fin_cases i <;> rfl
  have R : n11101010110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010101100V,n111010101101V⟩

def n1110101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101010110T n11101010111T
theorem n1110101011V : n1110101011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101011B := by
  change _ ∧ n11101010110T.valid _ _ (n1110101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101010111T.valid _ _ (n1110101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101010110B := by funext i; fin_cases i <;> rfl
  have R : n1110101011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101010110V,n11101010111V⟩

def n111010101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110101010T n1110101011T
theorem n111010101V : n111010101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010101B := by
  change _ ∧ n1110101010T.valid _ _ (n111010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101011T.valid _ _ (n111010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110101010B := by funext i; fin_cases i <;> rfl
  have R : n111010101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101010V,n1110101011V⟩

def n11101010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010100T n111010101T
theorem n11101010V : n11101010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101010B := by
  change _ ∧ n111010100T.valid _ _ (n11101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010101T.valid _ _ (n11101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010100B := by funext i; fin_cases i <;> rfl
  have R : n11101010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010100V,n111010101V⟩

def n1110101110000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11101011100000T n11101011100001T
theorem n1110101110000V : n1110101110000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101110000B := by
  change _ ∧ n11101011100000T.valid _ _ (n1110101110000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101011100001T.valid _ _ (n1110101110000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101110000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11101011100000B := by funext i; fin_cases i <;> rfl
  have R : n1110101110000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11101011100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101011100000V,n11101011100001V⟩

def n111010111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1110101110000T n1110101110001T
theorem n111010111000V : n111010111000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010111000B := by
  change _ ∧ n1110101110000T.valid _ _ (n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101110001T.valid _ _ (n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1110101110000B := by funext i; fin_cases i <;> rfl
  have R : n111010111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1110101110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101110000V,n1110101110001V⟩

def n11101011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,3584),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111010111000T n111010111001T
theorem n11101011100V : n11101011100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101011100B := by
  change _ ∧ n111010111000T.valid _ _ (n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010111001T.valid _ _ (n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111010111000B := by funext i; fin_cases i <;> rfl
  have R : n11101011100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010111000V,n111010111001V⟩

def n1110101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11101011100T n11101011101T
theorem n1110101110V : n1110101110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101110B := by
  change _ ∧ n11101011100T.valid _ _ (n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101011101T.valid _ _ (n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11101011100B := by funext i; fin_cases i <;> rfl
  have R : n1110101110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101011100V,n11101011101V⟩

def n111010111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110101110T n1110101111T
theorem n111010111V : n111010111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010111B := by
  change _ ∧ n1110101110T.valid _ _ (n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101111T.valid _ _ (n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110101110B := by funext i; fin_cases i <;> rfl
  have R : n111010111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110101110V,n1110101111V⟩

def n11101011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111010110T n111010111T
theorem n11101011V : n11101011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101011B := by
  change _ ∧ n111010110T.valid _ _ (n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111010111T.valid _ _ (n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111010110B := by funext i; fin_cases i <;> rfl
  have R : n11101011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010110V,n111010111V⟩

def n1110101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101010T n11101011T
theorem n1110101V : n1110101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110101B := by
  change _ ∧ n11101010T.valid _ _ (n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101011T.valid _ _ (n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101010B := by funext i; fin_cases i <;> rfl
  have R : n1110101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101010V,n11101011V⟩

def n111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110100T n1110101T
theorem n111010V : n111010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111010B := by
  change _ ∧ n1110100T.valid _ _ (n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110101T.valid _ _ (n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110100B := by funext i; fin_cases i <;> rfl
  have R : n111010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100V,n1110101V⟩

def n111011001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1110110010T n1110110011T
theorem n111011001V : n111011001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011001B := by
  change _ ∧ n1110110010T.valid _ _ (n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110110011T.valid _ _ (n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1110110010B := by funext i; fin_cases i <;> rfl
  have R : n111011001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1110110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110010V,n1110110011V⟩

def n11101100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011000T n111011001T
theorem n11101100V : n11101100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101100B := by
  change _ ∧ n111011000T.valid _ _ (n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011001T.valid _ _ (n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011000B := by funext i; fin_cases i <;> rfl
  have R : n11101100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011000V,n111011001V⟩

def n11101101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011010T n111011011T
theorem n11101101V : n11101101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101101B := by
  change _ ∧ n111011010T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011011T.valid _ _ (n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011010B := by funext i; fin_cases i <;> rfl
  have R : n11101101B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011010V,n111011011V⟩

def n1110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101100T n11101101T
theorem n1110110V : n1110110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110110B := by
  change _ ∧ n11101100T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101101T.valid _ _ (n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101100B := by funext i; fin_cases i <;> rfl
  have R : n1110110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101100V,n11101101V⟩

def n11101110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111011100T n111011101T
theorem n11101110V : n11101110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101110B := by
  change _ ∧ n111011100T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011101T.valid _ _ (n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111011100B := by funext i; fin_cases i <;> rfl
  have R : n11101110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111011100V,n111011101V⟩

def n1110111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11101110T n11101111T
theorem n1110111V : n1110111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110111B := by
  change _ ∧ n11101110T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101111T.valid _ _ (n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11101110B := by funext i; fin_cases i <;> rfl
  have R : n1110111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11101110V,n11101111V⟩

def n111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1110110T n1110111T
theorem n111011V : n111011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111011B := by
  change _ ∧ n1110110T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1110111T.valid _ _ (n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1110110B := by funext i; fin_cases i <;> rfl
  have R : n111011B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110V,n1110111V⟩

def n11101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111010T n111011T
theorem n11101V : n11101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11101B := by
  change _ ∧ n111010T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111011T.valid _ _ (n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111010B := by funext i; fin_cases i <;> rfl
  have R : n11101B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010V,n111011V⟩

def n1110B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n11111000100000001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3712,3840),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100000001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000000010T n111110001000000011T
theorem n11111000100000001V : n11111000100000001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100000001B := by
  change _ ∧ n111110001000000010T.valid _ _ (n11111000100000001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000000011T.valid _ _ (n11111000100000001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100000001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000000010B := by funext i; fin_cases i <;> rfl
  have R : n11111000100000001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000000010V,n111110001000000011V⟩

def n1111100010000000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010000000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100000000T n11111000100000001T
theorem n1111100010000000V : n1111100010000000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010000000B := by
  change _ ∧ n11111000100000000T.valid _ _ (n1111100010000000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100000001T.valid _ _ (n1111100010000000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010000000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100000000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010000000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100000000V,n11111000100000001V⟩

def n1111100010000001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010000001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100000010T n11111000100000011T
theorem n1111100010000001V : n1111100010000001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010000001B := by
  change _ ∧ n11111000100000010T.valid _ _ (n1111100010000001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100000011T.valid _ _ (n1111100010000001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010000001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100000010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010000001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100000010V,n11111000100000011V⟩

def n111110001000000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010000000T n1111100010000001T
theorem n111110001000000V : n111110001000000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000000B := by
  change _ ∧ n1111100010000000T.valid _ _ (n111110001000000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010000001T.valid _ _ (n111110001000000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010000000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000000B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010000000V,n1111100010000001V⟩

def n1111100010000010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2304,2560),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010000010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100000100T n11111000100000101T
theorem n1111100010000010V : n1111100010000010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010000010B := by
  change _ ∧ n11111000100000100T.valid _ _ (n1111100010000010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100000101T.valid _ _ (n1111100010000010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010000010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100000100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010000010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100000100V,n11111000100000101V⟩

def n111110001000001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010000010T n1111100010000011T
theorem n111110001000001V : n111110001000001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000001B := by
  change _ ∧ n1111100010000010T.valid _ _ (n111110001000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010000011T.valid _ _ (n111110001000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010000010B := by funext i; fin_cases i <;> rfl
  have R : n111110001000001B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010000010V,n1111100010000011V⟩

def n11111000100000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001000000T n111110001000001T
theorem n11111000100000V : n11111000100000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100000B := by
  change _ ∧ n111110001000000T.valid _ _ (n11111000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000001T.valid _ _ (n11111000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001000000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000000V,n111110001000001V⟩

def n11111000100001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2304,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001000010T n111110001000011T
theorem n11111000100001V : n11111000100001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100001B := by
  change _ ∧ n111110001000010T.valid _ _ (n11111000100001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000011T.valid _ _ (n11111000100001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001000010B := by funext i; fin_cases i <;> rfl
  have R : n11111000100001B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000010V,n111110001000011V⟩

def n1111100010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000100000T n11111000100001T
theorem n1111100010000V : n1111100010000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010000B := by
  change _ ∧ n11111000100000T.valid _ _ (n1111100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100001T.valid _ _ (n1111100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000100000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100000V,n11111000100001V⟩

def n111110001000100000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2176),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000100000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010001000000T n1111100010001000001T
theorem n111110001000100000V : n111110001000100000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000100000B := by
  change _ ∧ n1111100010001000000T.valid _ _ (n111110001000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001000001T.valid _ _ (n111110001000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010001000000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000100000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010001000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001000000V,n1111100010001000001V⟩

def n11111000100010000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,3968),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000100000T n111110001000100001T
theorem n11111000100010000V : n11111000100010000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100010000B := by
  change _ ∧ n111110001000100000T.valid _ _ (n11111000100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000100001T.valid _ _ (n11111000100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000100000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010000B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100000V,n111110001000100001V⟩

def n11111000100010001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2176),(2048,2176)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110001000100010000T n111110001000100010001T
theorem n11111000100010001000V : n11111000100010001000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100010001000B := by
  change _ ∧ n111110001000100010000T.valid _ _ (n11111000100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000100010001T.valid _ _ (n11111000100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110001000100010000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110001000100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100010000V,n111110001000100010001V⟩

def n1111100010001000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2176),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000100010001000T n11111000100010001001T
theorem n1111100010001000100V : n1111100010001000100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010001000100B := by
  change _ ∧ n11111000100010001000T.valid _ _ (n1111100010001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010001001T.valid _ _ (n1111100010001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000100010001000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111000100010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010001000V,n11111000100010001001V⟩

def n111110001000100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2176),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100010001000100T n1111100010001000101T
theorem n111110001000100010V : n111110001000100010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000100010B := by
  change _ ∧ n1111100010001000100T.valid _ _ (n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001000101T.valid _ _ (n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100010001000100B := by funext i; fin_cases i <;> rfl
  have R : n111110001000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111100010001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001000100V,n1111100010001000101V⟩

def n11111000100010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3968,4096),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110001000100010T n111110001000100011T
theorem n11111000100010001V : n11111000100010001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100010001B := by
  change _ ∧ n111110001000100010T.valid _ _ (n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000100011T.valid _ _ (n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110001000100010B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111110001000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100010V,n111110001000100011V⟩

def n1111100010001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11111000100010000T n11111000100010001T
theorem n1111100010001000V : n1111100010001000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010001000B := by
  change _ ∧ n11111000100010000T.valid _ _ (n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100010001T.valid _ _ (n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11111000100010000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111000100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010000V,n11111000100010001V⟩

def n111110001000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1111100010001000T n1111100010001001T
theorem n111110001000100V : n111110001000100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000100B := by
  change _ ∧ n1111100010001000T.valid _ _ (n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001001T.valid _ _ (n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1111100010001000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111100010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010001000V,n1111100010001001V⟩

def n11111000100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2304),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001000100T n111110001000101T
theorem n11111000100010V : n11111000100010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100010B := by
  change _ ∧ n111110001000100T.valid _ _ (n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001000101T.valid _ _ (n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001000100B := by funext i; fin_cases i <;> rfl
  have R : n11111000100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000100V,n111110001000101V⟩

def n1111100010001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2048,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000100010T n11111000100011T
theorem n1111100010001V : n1111100010001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010001B := by
  change _ ∧ n11111000100010T.valid _ _ (n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100011T.valid _ _ (n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000100010B := by funext i; fin_cases i <;> rfl
  have R : n1111100010001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100010V,n11111000100011V⟩

def n111110001000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010000T n1111100010001T
theorem n111110001000V : n111110001000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001000B := by
  change _ ∧ n1111100010000T.valid _ _ (n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010001T.valid _ _ (n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010000B := by funext i; fin_cases i <;> rfl
  have R : n111110001000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010000V,n1111100010001V⟩

def n11111000100100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001001000T n111110001001001T
theorem n11111000100100V : n11111000100100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100100B := by
  change _ ∧ n111110001001000T.valid _ _ (n11111000100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001001001T.valid _ _ (n11111000100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001001000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100100B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001001000V,n111110001001001V⟩

def n1111100010010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000100100T n11111000100101T
theorem n1111100010010V : n1111100010010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010010B := by
  change _ ∧ n11111000100100T.valid _ _ (n1111100010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000100101T.valid _ _ (n1111100010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000100100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010010B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100100V,n11111000100101V⟩

def n111110001001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010010T n1111100010011T
theorem n111110001001V : n111110001001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001001B := by
  change _ ∧ n1111100010010T.valid _ _ (n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010011T.valid _ _ (n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010010B := by funext i; fin_cases i <;> rfl
  have R : n111110001001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010010V,n1111100010011V⟩

def n11111000100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110001000T n111110001001T
theorem n11111000100V : n11111000100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000100B := by
  change _ ∧ n111110001000T.valid _ _ (n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001001T.valid _ _ (n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110001000B := by funext i; fin_cases i <;> rfl
  have R : n11111000100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001000V,n111110001001V⟩

def n11111000101000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2304),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n111110001010000T n111110001010001T
theorem n11111000101000V : n11111000101000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000101000B := by
  change _ ∧ n111110001010000T.valid _ _ (n11111000101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001010001T.valid _ _ (n11111000101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n111110001010000B := by funext i; fin_cases i <;> rfl
  have R : n11111000101000B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111110001010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010000V,n111110001010001V⟩

def n1111100010100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n11111000101000T n11111000101001T
theorem n1111100010100V : n1111100010100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010100B := by
  change _ ∧ n11111000101000T.valid _ _ (n1111100010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101001T.valid _ _ (n1111100010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n11111000101000B := by funext i; fin_cases i <;> rfl
  have R : n1111100010100B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11111000101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000101000V,n11111000101001V⟩

def n111110001010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100010100T n1111100010101T
theorem n111110001010V : n111110001010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001010B := by
  change _ ∧ n1111100010100T.valid _ _ (n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100010101T.valid _ _ (n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100010100B := by funext i; fin_cases i <;> rfl
  have R : n111110001010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010100V,n1111100010101V⟩

def n11111000101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2560,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110001010T n111110001011T
theorem n11111000101V : n11111000101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000101B := by
  change _ ∧ n111110001010T.valid _ _ (n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001011T.valid _ _ (n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110001010B := by funext i; fin_cases i <;> rfl
  have R : n11111000101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110001010V,n111110001011V⟩

def n1111100010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111000100T n11111000101T
theorem n1111100010V : n1111100010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100010B := by
  change _ ∧ n11111000100T.valid _ _ (n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111000101T.valid _ _ (n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111000100B := by funext i; fin_cases i <;> rfl
  have R : n1111100010B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000100V,n11111000101V⟩

def n111110001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1111100010T n1111100011T
theorem n111110001V : n111110001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110001B := by
  change _ ∧ n1111100010T.valid _ _ (n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100011T.valid _ _ (n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1111100010B := by funext i; fin_cases i <;> rfl
  have R : n111110001B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1111100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100010V,n1111100011V⟩

def n11111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110000T n111110001T
theorem n11111000V : n11111000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111000B := by
  change _ ∧ n111110000T.valid _ _ (n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110001T.valid _ _ (n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110000B := by funext i; fin_cases i <;> rfl
  have R : n11111000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110000V,n111110001V⟩

def n111110011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011000T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n1111100110000T n1111100110001T
theorem n111110011000V : n111110011000T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110011000B := by
  change _ ∧ n1111100110000T.valid _ _ (n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100110001T.valid _ _ (n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n1111100110000B := by funext i; fin_cases i <;> rfl
  have R : n111110011000B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1111100110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110000V,n1111100110001V⟩

def n11111001100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,2560),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n111110011000T n111110011001T
theorem n11111001100V : n11111001100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111001100B := by
  change _ ∧ n111110011000T.valid _ _ (n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011001T.valid _ _ (n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n111110011000B := by funext i; fin_cases i <;> rfl
  have R : n11111001100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n111110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110011000V,n111110011001V⟩

def n1111100110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n11111001100T n11111001101T
theorem n1111100110V : n1111100110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100110B := by
  change _ ∧ n11111001100T.valid _ _ (n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111001101T.valid _ _ (n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n11111001100B := by funext i; fin_cases i <;> rfl
  have R : n1111100110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n11111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111001100V,n11111001101V⟩

def n111110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n1111100110T n1111100111T
theorem n111110011V : n111110011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110011B := by
  change _ ∧ n1111100110T.valid _ _ (n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111100111T.valid _ _ (n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n1111100110B := by funext i; fin_cases i <;> rfl
  have R : n111110011B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n1111100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100110V,n1111100111V⟩

def n11111001B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111001T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110010T n111110011T
theorem n11111001V : n11111001T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111001B := by
  change _ ∧ n111110010T.valid _ _ (n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110011T.valid _ _ (n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110010B := by funext i; fin_cases i <;> rfl
  have R : n11111001B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110010V,n111110011V⟩

def n1111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111000T n11111001T
theorem n1111100V : n1111100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111100B := by
  change _ ∧ n11111000T.valid _ _ (n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111001T.valid _ _ (n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111000B := by funext i; fin_cases i <;> rfl
  have R : n1111100B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111000V,n11111001V⟩

def n11111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111010T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110100T n111110101T
theorem n11111010V : n11111010T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111010B := by
  change _ ∧ n111110100T.valid _ _ (n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110101T.valid _ _ (n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110100B := by funext i; fin_cases i <;> rfl
  have R : n11111010B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110100V,n111110101V⟩

def n11111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111011T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111110110T n111110111T
theorem n11111011V : n11111011T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111011B := by
  change _ ∧ n111110110T.valid _ _ (n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111110111T.valid _ _ (n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111110110B := by funext i; fin_cases i <;> rfl
  have R : n11111011B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110110V,n111110111V⟩

def n1111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111101T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111010T n11111011T
theorem n1111101V : n1111101T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111101B := by
  change _ ∧ n11111010T.valid _ _ (n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111011T.valid _ _ (n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111010B := by funext i; fin_cases i <;> rfl
  have R : n1111101B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111010V,n11111011V⟩

def n111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111100T n1111101T
theorem n111110V : n111110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111110B := by
  change _ ∧ n1111100T.valid _ _ (n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111101T.valid _ _ (n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111100B := by funext i; fin_cases i <;> rfl
  have R : n111110B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111100V,n1111101V⟩

def n11111100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111100T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n111111000T n111111001T
theorem n11111100V : n11111100T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111100B := by
  change _ ∧ n111111000T.valid _ _ (n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n111111001T.valid _ _ (n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n111111000B := by funext i; fin_cases i <;> rfl
  have R : n11111100B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n111111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111111000V,n111111001V⟩

def n1111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111110T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n11111100T n11111101T
theorem n1111110V : n1111110T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111110B := by
  change _ ∧ n11111100T.valid _ _ (n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111101T.valid _ _ (n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n11111100B := by funext i; fin_cases i <;> rfl
  have R : n1111110B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n11111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11111100V,n11111101V⟩

def n111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n1111110T n1111111T
theorem n111111V : n111111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111111B := by
  change _ ∧ n1111110T.valid _ _ (n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111111T.valid _ _ (n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n1111110B := by funext i; fin_cases i <;> rfl
  have R : n111111B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n1111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111110V,n1111111V⟩

def n11111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n111110T n111111T
theorem n11111V : n11111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11111B := by
  change _ ∧ n111110T.valid _ _ (n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n111111T.valid _ _ (n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n111110B := by funext i; fin_cases i <;> rfl
  have R : n11111B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111110V,n111111V⟩

def n1111B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n11110T n11111T
theorem n1111V : n1111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1111B := by
  change _ ∧ n11110T.valid _ _ (n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n11111T.valid _ _ (n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n11110B := by funext i; fin_cases i <;> rfl
  have R : n1111B.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n11111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110V,n11111V⟩

def n111B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j7.ncut) Witness := .split (⟨3,by decide⟩ : Fin System.j7.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true)
  have L : n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨3,by decide⟩ : Fin System.j7.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j7.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j7.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true)
  have L : n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨2,by decide⟩ : Fin System.j7.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

def n1B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,4096),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1T : GridCover (Fin System.j7.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j7.ncut) n10T n11T
theorem n1V : n1T.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) n1B := by
  change _ ∧ n10T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false) ∧ n11T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true)
  have L : n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) false=n10B := by funext i; fin_cases i <;> rfl
  have R : n1B.halve (⟨1,by decide⟩ : Fin System.j7.ncut) true=n11B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10V,n11V⟩

def nRootB : GridBox (Fin System.j7.ncut) := fun i => (#[(0,4096),(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def nRootT : GridCover (Fin System.j7.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j7.ncut) n0T n1T
theorem nRootV : nRootT.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) nRootB := by
  change _ ∧ n0T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false) ∧ n1T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true)
  have L : nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) false=n0B := by funext i; fin_cases i <;> rfl
  have R : nRootB.halve (⟨0,by decide⟩ : Fin System.j7.ncut) true=n1B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n0V,n1V⟩

theorem verified : nRootT.valid (certificateCheck System.j7 0 atomColumns) (orderRequired System.j7) (unitGrid System.j7) := by
  have E : unitGrid System.j7 = nRootB := by funext i; fin_cases i <;> rfl
  rw [E]
  exact nRootV

#print axioms verified

end HTTrees.Section8.CertJ7R1
