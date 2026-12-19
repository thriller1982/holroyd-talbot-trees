module

public import HTTrees.CertJ2R1Split1

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101010T n10101011T
theorem n1010101V : n1010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010101B := by
  change _ ∧ n10101010T.valid _ _ (n1010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101011T.valid _ _ (n1010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101010B := by funext i; fin_cases i <;> rfl
  have R : n1010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101010V,n10101011V⟩

def n101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010100T n1010101T
theorem n101010V : n101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101010B := by
  change _ ∧ n1010100T.valid _ _ (n101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010101T.valid _ _ (n101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010100B := by funext i; fin_cases i <;> rfl
  have R : n101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010100V,n1010101V⟩

def n1010111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1024,1536),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101110010T n10101110011T
theorem n1010111001V : n1010111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111001B := by
  change _ ∧ n10101110010T.valid _ _ (n1010111001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101110011T.valid _ _ (n1010111001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101110010B := by funext i; fin_cases i <;> rfl
  have R : n1010111001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101110010V,n10101110011V⟩

def n101011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,1536),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111000T n1010111001T
theorem n101011100V : n101011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011100B := by
  change _ ∧ n1010111000T.valid _ _ (n101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111001T.valid _ _ (n101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111000B := by funext i; fin_cases i <;> rfl
  have R : n101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111000V,n1010111001V⟩

def n10101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,1536),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011100T n101011101T
theorem n10101110V : n10101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101110B := by
  change _ ∧ n101011100T.valid _ _ (n10101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011101T.valid _ _ (n10101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011100B := by funext i; fin_cases i <;> rfl
  have R : n10101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011100V,n101011101V⟩

def n101011110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101000T n1010111101001T
theorem n101011110100V : n101011110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110100B := by
  change _ ∧ n1010111101000T.valid _ _ (n101011110100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101001T.valid _ _ (n101011110100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101000B := by funext i; fin_cases i <;> rfl
  have R : n101011110100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101000V,n1010111101001V⟩

def n10101111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,1792),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110100T n101011110101T
theorem n10101111010V : n10101111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111010B := by
  change _ ∧ n101011110100T.valid _ _ (n10101111010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110101T.valid _ _ (n10101111010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110100B := by funext i; fin_cases i <;> rfl
  have R : n10101111010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110100V,n101011110101V⟩

def n101011110110110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2040,2048),(3072,3080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101101101101101101100T n1010111101101101101101101101T
theorem n101011110110110110110110110V : n101011110110110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110110110110110110B := by
  change _ ∧ n1010111101101101101101101100T.valid _ _ (n101011110110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101101101101101101T.valid _ _ (n101011110110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101101101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101101101101101101100V,n1010111101101101101101101101V⟩

def n10101111011011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2040,2048),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110110110110110110T n101011110110110110110110111T
theorem n10101111011011011011011011V : n10101111011011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011011011011011011B := by
  change _ ∧ n101011110110110110110110110T.valid _ _ (n10101111011011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110110110110110110111T.valid _ _ (n10101111011011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110110110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110110110110110110V,n101011110110110110110110111V⟩

def n1010111101101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2032,2048),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111011011011011011010T n10101111011011011011011011T
theorem n1010111101101101101101101V : n1010111101101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101101101101101101B := by
  change _ ∧ n10101111011011011011011010T.valid _ _ (n1010111101101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011011011011011011T.valid _ _ (n1010111101101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111011011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111011011011011011010V,n10101111011011011011011011V⟩

def n101011110110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2032,2048),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101101101101101100T n1010111101101101101101101T
theorem n101011110110110110110110V : n101011110110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110110110110110B := by
  change _ ∧ n1010111101101101101101100T.valid _ _ (n101011110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101101101101101T.valid _ _ (n101011110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101101101101101100V,n1010111101101101101101101V⟩

def n10101111011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2032,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110110110110110T n101011110110110110110111T
theorem n10101111011011011011011V : n10101111011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011011011011011B := by
  change _ ∧ n101011110110110110110110T.valid _ _ (n10101111011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110110110110110111T.valid _ _ (n10101111011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110110110110110V,n101011110110110110110111V⟩

def n1010111101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2016,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111011011011011010T n10101111011011011011011T
theorem n1010111101101101101101V : n1010111101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101101101101101B := by
  change _ ∧ n10101111011011011011010T.valid _ _ (n1010111101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011011011011011T.valid _ _ (n1010111101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111011011011011010V,n10101111011011011011011V⟩

def n101011110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2016,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101101101101100T n1010111101101101101101T
theorem n101011110110110110110V : n101011110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110110110110B := by
  change _ ∧ n1010111101101101101100T.valid _ _ (n101011110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101101101101T.valid _ _ (n101011110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101101101101100V,n1010111101101101101101V⟩

def n10101111011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2016,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110110110110T n101011110110110110111T
theorem n10101111011011011011V : n10101111011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011011011011B := by
  change _ ∧ n101011110110110110110T.valid _ _ (n10101111011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110110110110111T.valid _ _ (n10101111011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110110110110V,n101011110110110110111V⟩

def n1010111101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(1984,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111011011011010T n10101111011011011011T
theorem n1010111101101101101V : n1010111101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101101101101B := by
  change _ ∧ n10101111011011011010T.valid _ _ (n1010111101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011011011011T.valid _ _ (n1010111101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111011011011010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111011011011010V,n10101111011011011011V⟩

def n101011110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1984,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101101101100T n1010111101101101101T
theorem n101011110110110110V : n101011110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110110110B := by
  change _ ∧ n1010111101101101100T.valid _ _ (n101011110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101101101T.valid _ _ (n101011110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101101101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101101101100V,n1010111101101101101V⟩

def n10101111011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1984,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110110110T n101011110110110111T
theorem n10101111011011011V : n10101111011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011011011B := by
  change _ ∧ n101011110110110110T.valid _ _ (n10101111011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110110110111T.valid _ _ (n10101111011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110110110V,n101011110110110111V⟩

def n1010111101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(1920,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111011011010T n10101111011011011T
theorem n1010111101101101V : n1010111101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101101101B := by
  change _ ∧ n10101111011011010T.valid _ _ (n1010111101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011011011T.valid _ _ (n1010111101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111011011010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111011011010V,n10101111011011011V⟩

def n101011110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101101100T n1010111101101101T
theorem n101011110110110V : n101011110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110110B := by
  change _ ∧ n1010111101101100T.valid _ _ (n101011110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101101T.valid _ _ (n101011110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101101100V,n1010111101101101V⟩

def n10101111011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1920,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110110T n101011110110111T
theorem n10101111011011V : n10101111011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011011B := by
  change _ ∧ n101011110110110T.valid _ _ (n10101111011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110110111T.valid _ _ (n10101111011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110110V,n101011110110111V⟩

def n1010111101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(1792,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111011010T n10101111011011T
theorem n1010111101101V : n1010111101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101101B := by
  change _ ∧ n10101111011010T.valid _ _ (n1010111101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011011T.valid _ _ (n1010111101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111011010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111011010V,n10101111011011V⟩

def n101011110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111101100T n1010111101101T
theorem n101011110110V : n101011110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110110B := by
  change _ ∧ n1010111101100T.valid _ _ (n101011110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101101T.valid _ _ (n101011110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111101100B := by funext i; fin_cases i <;> rfl
  have R : n101011110110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111101100V,n1010111101101V⟩

def n10101111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1792,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110110T n101011110111T
theorem n10101111011V : n10101111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111011B := by
  change _ ∧ n101011110110T.valid _ _ (n10101111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011110111T.valid _ _ (n10101111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110110B := by funext i; fin_cases i <;> rfl
  have R : n10101111011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110110V,n101011110111V⟩

def n1010111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101111010T n10101111011T
theorem n1010111101V : n1010111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111101B := by
  change _ ∧ n10101111010T.valid _ _ (n1010111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111011T.valid _ _ (n1010111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101111010B := by funext i; fin_cases i <;> rfl
  have R : n1010111101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101111010V,n10101111011V⟩

def n101011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010111100T n1010111101T
theorem n101011110V : n101011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011110B := by
  change _ ∧ n1010111100T.valid _ _ (n101011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111101T.valid _ _ (n101011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010111100B := by funext i; fin_cases i <;> rfl
  have R : n101011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010111100V,n1010111101V⟩

def n10101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1536,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101011110T n101011111T
theorem n10101111V : n10101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101111B := by
  change _ ∧ n101011110T.valid _ _ (n10101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011111T.valid _ _ (n10101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101011110B := by funext i; fin_cases i <;> rfl
  have R : n10101111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101011110V,n101011111V⟩

def n1010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10101110T n10101111T
theorem n1010111V : n1010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010111B := by
  change _ ∧ n10101110T.valid _ _ (n1010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101111T.valid _ _ (n1010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10101110B := by funext i; fin_cases i <;> rfl
  have R : n1010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10101110V,n10101111V⟩

def n101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010110T n1010111T
theorem n101011V : n101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101011B := by
  change _ ∧ n1010110T.valid _ _ (n101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1010111T.valid _ _ (n101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010110B := by funext i; fin_cases i <;> rfl
  have R : n101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010110V,n1010111V⟩

def n10101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(1024,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101010T n101011T
theorem n10101V : n10101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10101B := by
  change _ ∧ n101010T.valid _ _ (n10101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101011T.valid _ _ (n10101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101010B := by funext i; fin_cases i <;> rfl
  have R : n10101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101010V,n101011V⟩

def n1010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10100T n10101T
theorem n1010V : n1010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1010B := by
  change _ ∧ n10100T.valid _ _ (n1010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10101T.valid _ _ (n1010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10100B := by funext i; fin_cases i <;> rfl
  have R : n1010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10100V,n10101V⟩

def n10111001001101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001001101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110010011010T n101110010011011T
theorem n10111001001101V : n10111001001101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001001101B := by
  change _ ∧ n101110010011010T.valid _ _ (n10111001001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110010011011T.valid _ _ (n10111001001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110010011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110010011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010011010V,n101110010011011V⟩

def n1011100100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1792,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001001100T n10111001001101T
theorem n1011100100110V : n1011100100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100100110B := by
  change _ ∧ n10111001001100T.valid _ _ (n1011100100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001001101T.valid _ _ (n1011100100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001001100B := by funext i; fin_cases i <;> rfl
  have R : n1011100100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001001100V,n10111001001101V⟩

def n101110010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100100110T n1011100100111T
theorem n101110010011V : n101110010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110010011B := by
  change _ ∧ n1011100100110T.valid _ _ (n101110010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100100111T.valid _ _ (n101110010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100100110B := by funext i; fin_cases i <;> rfl
  have R : n101110010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100100110V,n1011100100111V⟩

def n10111001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110010010T n101110010011T
theorem n10111001001V : n10111001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001001B := by
  change _ ∧ n101110010010T.valid _ _ (n10111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110010011T.valid _ _ (n10111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110010010B := by funext i; fin_cases i <;> rfl
  have R : n10111001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010010V,n101110010011V⟩

def n1011100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001000T n10111001001T
theorem n1011100100V : n1011100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100100B := by
  change _ ∧ n10111001000T.valid _ _ (n1011100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001001T.valid _ _ (n1011100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001000B := by funext i; fin_cases i <;> rfl
  have R : n1011100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001000V,n10111001001V⟩

def n101110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100100T n1011100101T
theorem n101110010V : n101110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110010B := by
  change _ ∧ n1011100100T.valid _ _ (n101110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100101T.valid _ _ (n101110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100100B := by funext i; fin_cases i <;> rfl
  have R : n101110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100100V,n1011100101V⟩

def n10111001101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011010010T n101110011010011T
theorem n10111001101001V : n10111001101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101001B := by
  change _ ∧ n101110011010010T.valid _ _ (n10111001101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011010011T.valid _ _ (n10111001101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011010010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011010010V,n101110011010011V⟩

def n1011100110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101000T n10111001101001T
theorem n1011100110100V : n1011100110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110100B := by
  change _ ∧ n10111001101000T.valid _ _ (n1011100110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101001T.valid _ _ (n1011100110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101000B := by funext i; fin_cases i <;> rfl
  have R : n1011100110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101000V,n10111001101001V⟩

def n101110011010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110100T n1011100110101T
theorem n101110011010V : n101110011010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011010B := by
  change _ ∧ n1011100110100T.valid _ _ (n101110011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110101T.valid _ _ (n101110011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110100B := by funext i; fin_cases i <;> rfl
  have R : n101110011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110100V,n1011100110101V⟩

def n101110011011010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110100T n1011100110110101T
theorem n101110011011010V : n101110011011010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011010B := by
  change _ ∧ n1011100110110100T.valid _ _ (n101110011011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110110101T.valid _ _ (n101110011011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110100B := by funext i; fin_cases i <;> rfl
  have R : n101110011011010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110100V,n1011100110110101V⟩

def n1011100110110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3080),(2032,2048),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101101101101101100T n10111001101101101101101101T
theorem n1011100110110110110110110V : n1011100110110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110110110110110110B := by
  change _ ∧ n10111001101101101101101100T.valid _ _ (n1011100110110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101101101101101101T.valid _ _ (n1011100110110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101101101101101100V,n10111001101101101101101101V⟩

def n101110011011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2032,2048),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110110110110110T n1011100110110110110110111T
theorem n101110011011011011011011V : n101110011011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011011011011011B := by
  change _ ∧ n1011100110110110110110110T.valid _ _ (n101110011011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110110110110110111T.valid _ _ (n101110011011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n101110011011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110110110110110V,n1011100110110110110110111V⟩

def n10111001101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2032,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011011011011011010T n101110011011011011011011T
theorem n10111001101101101101101V : n10111001101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101101101101101B := by
  change _ ∧ n101110011011011011011010T.valid _ _ (n10111001101101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011011011011011011T.valid _ _ (n10111001101101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011011011011011010V,n101110011011011011011011V⟩

def n1011100110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2016,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101101101101100T n10111001101101101101101T
theorem n1011100110110110110110V : n1011100110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110110110110110B := by
  change _ ∧ n10111001101101101101100T.valid _ _ (n1011100110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101101101101101T.valid _ _ (n1011100110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101101101101100V,n10111001101101101101101V⟩

def n101110011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2016,2048),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110110110110T n1011100110110110110111T
theorem n101110011011011011011V : n101110011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011011011011B := by
  change _ ∧ n1011100110110110110110T.valid _ _ (n101110011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110110110110111T.valid _ _ (n101110011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n101110011011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110110110110V,n1011100110110110110111V⟩

def n10111001101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2016,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011011011011010T n101110011011011011011T
theorem n10111001101101101101V : n10111001101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101101101101B := by
  change _ ∧ n101110011011011011010T.valid _ _ (n10111001101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011011011011011T.valid _ _ (n10111001101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011011011011010V,n101110011011011011011V⟩

def n1011100110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(1984,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101101101100T n10111001101101101101T
theorem n1011100110110110110V : n1011100110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110110110110B := by
  change _ ∧ n10111001101101101100T.valid _ _ (n1011100110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101101101101T.valid _ _ (n1011100110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101101101100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101101101100V,n10111001101101101101V⟩

def n101110011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1984,2048),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110110110T n1011100110110110111T
theorem n101110011011011011V : n101110011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011011011B := by
  change _ ∧ n1011100110110110110T.valid _ _ (n101110011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110110110111T.valid _ _ (n101110011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110110110B := by funext i; fin_cases i <;> rfl
  have R : n101110011011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110110110V,n1011100110110110111V⟩

def n10111001101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1984,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011011011010T n101110011011011011T
theorem n10111001101101101V : n10111001101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101101101B := by
  change _ ∧ n101110011011011010T.valid _ _ (n10111001101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011011011011T.valid _ _ (n10111001101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011011011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011011011010V,n101110011011011011V⟩

def n1011100110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1920,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101101100T n10111001101101101T
theorem n1011100110110110V : n1011100110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110110110B := by
  change _ ∧ n10111001101101100T.valid _ _ (n1011100110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101101101T.valid _ _ (n1011100110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101101100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101101100V,n10111001101101101V⟩

def n101110011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110110T n1011100110110111T
theorem n101110011011011V : n101110011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011011B := by
  change _ ∧ n1011100110110110T.valid _ _ (n101110011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110110111T.valid _ _ (n101110011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110110B := by funext i; fin_cases i <;> rfl
  have R : n101110011011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110110V,n1011100110110111V⟩

def n10111001101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011011010T n101110011011011T
theorem n10111001101101V : n10111001101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101101B := by
  change _ ∧ n101110011011010T.valid _ _ (n10111001101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011011011T.valid _ _ (n10111001101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011011010V,n101110011011011V⟩

def n1011100110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001101100T n10111001101101T
theorem n1011100110110V : n1011100110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110110B := by
  change _ ∧ n10111001101100T.valid _ _ (n1011100110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101101T.valid _ _ (n1011100110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001101100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001101100V,n10111001101101V⟩

def n101110011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110110T n1011100110111T
theorem n101110011011V : n101110011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011011B := by
  change _ ∧ n1011100110110T.valid _ _ (n101110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100110111T.valid _ _ (n101110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110110B := by funext i; fin_cases i <;> rfl
  have R : n101110011011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110110V,n1011100110111V⟩

def n10111001101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110011010T n101110011011T
theorem n10111001101V : n10111001101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001101B := by
  change _ ∧ n101110011010T.valid _ _ (n10111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011011T.valid _ _ (n10111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110011010B := by funext i; fin_cases i <;> rfl
  have R : n10111001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110011010V,n101110011011V⟩

def n1011100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111001100T n10111001101T
theorem n1011100110V : n1011100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100110B := by
  change _ ∧ n10111001100T.valid _ _ (n1011100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001101T.valid _ _ (n1011100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111001100B := by funext i; fin_cases i <;> rfl
  have R : n1011100110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111001100V,n10111001101V⟩

def n101110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100110T n1011100111T
theorem n101110011V : n101110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110011B := by
  change _ ∧ n1011100110T.valid _ _ (n101110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011100111T.valid _ _ (n101110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100110B := by funext i; fin_cases i <;> rfl
  have R : n101110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100110V,n1011100111V⟩

def n10111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110010T n101110011T
theorem n10111001V : n10111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111001B := by
  change _ ∧ n101110010T.valid _ _ (n10111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101110011T.valid _ _ (n10111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110010B := by funext i; fin_cases i <;> rfl
  have R : n10111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110010V,n101110011V⟩

def n1011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111000T n10111001T
theorem n1011100V : n1011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011100B := by
  change _ ∧ n10111000T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111001T.valid _ _ (n1011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111000B := by funext i; fin_cases i <;> rfl
  have R : n1011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000V,n10111001V⟩

def n101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011100T n1011101T
theorem n101110V : n101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101110B := by
  change _ ∧ n1011100T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011101T.valid _ _ (n101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011100B := by funext i; fin_cases i <;> rfl
  have R : n101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011100V,n1011101V⟩

def n1011110100100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3080),(2032,2048),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101001001001001001000T n10111101001001001001001001T
theorem n1011110100100100100100100V : n1011110100100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100100100100100100B := by
  change _ ∧ n10111101001001001001001000T.valid _ _ (n1011110100100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001001001001001001T.valid _ _ (n1011110100100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101001001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101001001001001001000V,n10111101001001001001001001V⟩

def n101111010010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2032,2048),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100100100100100T n1011110100100100100100101T
theorem n101111010010010010010010V : n101111010010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010010010010010B := by
  change _ ∧ n1011110100100100100100100T.valid _ _ (n101111010010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100100100100100101T.valid _ _ (n101111010010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n101111010010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100100100100100V,n1011110100100100100100101V⟩

def n10111101001001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2032,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010010010010010010T n101111010010010010010011T
theorem n10111101001001001001001V : n10111101001001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101001001001001001B := by
  change _ ∧ n101111010010010010010010T.valid _ _ (n10111101001001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111010010010010010011T.valid _ _ (n10111101001001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101001001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n10111101001001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111010010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010010010010010010V,n101111010010010010010011V⟩

def n1011110100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2016,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101001001001001000T n10111101001001001001001T
theorem n1011110100100100100100V : n1011110100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100100100100100B := by
  change _ ∧ n10111101001001001001000T.valid _ _ (n1011110100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001001001001001T.valid _ _ (n1011110100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101001001001001000V,n10111101001001001001001V⟩

def n101111010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2016,2048),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100100100100T n1011110100100100100101T
theorem n101111010010010010010V : n101111010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010010010010B := by
  change _ ∧ n1011110100100100100100T.valid _ _ (n101111010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100100100100101T.valid _ _ (n101111010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n101111010010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100100100100V,n1011110100100100100101V⟩

def n10111101001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2016,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010010010010010T n101111010010010010011T
theorem n10111101001001001001V : n10111101001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101001001001001B := by
  change _ ∧ n101111010010010010010T.valid _ _ (n10111101001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111010010010010011T.valid _ _ (n10111101001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n10111101001001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010010010010010V,n101111010010010010011V⟩

def n1011110100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(1984,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101001001001000T n10111101001001001001T
theorem n1011110100100100100V : n1011110100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100100100100B := by
  change _ ∧ n10111101001001001000T.valid _ _ (n1011110100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001001001001T.valid _ _ (n1011110100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101001001001000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101001001001000V,n10111101001001001001V⟩

def n101111010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1984,2048),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100100100T n1011110100100100101T
theorem n101111010010010010V : n101111010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010010010B := by
  change _ ∧ n1011110100100100100T.valid _ _ (n101111010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100100100101T.valid _ _ (n101111010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100100100B := by funext i; fin_cases i <;> rfl
  have R : n101111010010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100100100V,n1011110100100100101V⟩

def n10111101001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1984,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010010010010T n101111010010010011T
theorem n10111101001001001V : n10111101001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101001001001B := by
  change _ ∧ n101111010010010010T.valid _ _ (n10111101001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111010010010011T.valid _ _ (n10111101001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010010010010B := by funext i; fin_cases i <;> rfl
  have R : n10111101001001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010010010010V,n101111010010010011V⟩

def n1011110100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(1920,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101001001000T n10111101001001001T
theorem n1011110100100100V : n1011110100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100100100B := by
  change _ ∧ n10111101001001000T.valid _ _ (n1011110100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001001001T.valid _ _ (n1011110100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101001001000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101001001000V,n10111101001001001V⟩

def n101111010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100100T n1011110100100101T
theorem n101111010010010V : n101111010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010010B := by
  change _ ∧ n1011110100100100T.valid _ _ (n101111010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100100101T.valid _ _ (n101111010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100100B := by funext i; fin_cases i <;> rfl
  have R : n101111010010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100100V,n1011110100100101V⟩

def n101111010010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(3200,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100110T n1011110100100111T
theorem n101111010010011V : n101111010010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010011B := by
  change _ ∧ n1011110100100110T.valid _ _ (n101111010010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100100111T.valid _ _ (n101111010010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100110B := by funext i; fin_cases i <;> rfl
  have R : n101111010010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100110V,n1011110100100111V⟩

def n10111101001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1920,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010010010T n101111010010011T
theorem n10111101001001V : n10111101001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101001001B := by
  change _ ∧ n101111010010010T.valid _ _ (n10111101001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111010010011T.valid _ _ (n10111101001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010010010B := by funext i; fin_cases i <;> rfl
  have R : n10111101001001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010010010V,n101111010010011V⟩

def n1011110100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(1792,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101001000T n10111101001001T
theorem n1011110100100V : n1011110100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100100B := by
  change _ ∧ n10111101001000T.valid _ _ (n1011110100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001001T.valid _ _ (n1011110100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101001000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101001000V,n10111101001001V⟩

def n101111010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100100T n1011110100101T
theorem n101111010010V : n101111010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010010B := by
  change _ ∧ n1011110100100T.valid _ _ (n101111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100101T.valid _ _ (n101111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100100B := by funext i; fin_cases i <;> rfl
  have R : n101111010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100100V,n1011110100101V⟩

def n101111010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(3328,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100110T n1011110100111T
theorem n101111010011V : n101111010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010011B := by
  change _ ∧ n1011110100110T.valid _ _ (n101111010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110100111T.valid _ _ (n101111010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100110B := by funext i; fin_cases i <;> rfl
  have R : n101111010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100110V,n1011110100111V⟩

def n10111101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1792,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010010T n101111010011T
theorem n10111101001V : n10111101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101001B := by
  change _ ∧ n101111010010T.valid _ _ (n10111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111010011T.valid _ _ (n10111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010010B := by funext i; fin_cases i <;> rfl
  have R : n10111101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010010V,n101111010011V⟩

def n1011110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111101000T n10111101001T
theorem n1011110100V : n1011110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110100B := by
  change _ ∧ n10111101000T.valid _ _ (n1011110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101001T.valid _ _ (n1011110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111101000B := by funext i; fin_cases i <;> rfl
  have R : n1011110100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111101000V,n10111101001V⟩

def n101111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110100T n1011110101T
theorem n101111010V : n101111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111010B := by
  change _ ∧ n1011110100T.valid _ _ (n101111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110101T.valid _ _ (n101111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110100B := by funext i; fin_cases i <;> rfl
  have R : n101111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110100V,n1011110101V⟩

def n101111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110110T n1011110111T
theorem n101111011V : n101111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111011B := by
  change _ ∧ n1011110110T.valid _ _ (n101111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011110111T.valid _ _ (n101111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110110B := by funext i; fin_cases i <;> rfl
  have R : n101111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110110V,n1011110111V⟩

def n10111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1536,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101111010T n101111011T
theorem n10111101V : n10111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111101B := by
  change _ ∧ n101111010T.valid _ _ (n10111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111011T.valid _ _ (n10111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101111010B := by funext i; fin_cases i <;> rfl
  have R : n10111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101111010V,n101111011V⟩

def n1011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10111100T n10111101T
theorem n1011110V : n1011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011110B := by
  change _ ∧ n10111100T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111101T.valid _ _ (n1011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10111100B := by funext i; fin_cases i <;> rfl
  have R : n1011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111100V,n10111101V⟩

def n101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(1024,2048),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1011110T n1011111T
theorem n101111V : n101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101111B := by
  change _ ∧ n1011110T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011111T.valid _ _ (n101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1011110B := by funext i; fin_cases i <;> rfl
  have R : n101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011110V,n1011111V⟩

def n10111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(1024,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n101110T n101111T
theorem n10111V : n10111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10111B := by
  change _ ∧ n101110T.valid _ _ (n10111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101111T.valid _ _ (n10111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n101110B := by funext i; fin_cases i <;> rfl
  have R : n10111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110V,n101111V⟩

def n1011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10110T n10111T
theorem n1011V : n1011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1011B := by
  change _ ∧ n10110T.valid _ _ (n1011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n10111T.valid _ _ (n1011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10110B := by funext i; fin_cases i <;> rfl
  have R : n1011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n10111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110V,n10111V⟩

def n101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(0,2048),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1010T n1011T
theorem n101V : n101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n101B := by
  change _ ∧ n1010T.valid _ _ (n101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1011T.valid _ _ (n101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1010B := by funext i; fin_cases i <;> rfl
  have R : n101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1010V,n1011V⟩

def n10B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(0,2048),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n100T n101T
theorem n10V : n10T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n10B := by
  change _ ∧ n100T.valid _ _ (n10B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n101T.valid _ _ (n10B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n10B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n100B := by funext i; fin_cases i <;> rfl
  have R : n10B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n100V,n101V⟩

def n110001110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011100110T n1100011100111T
theorem n110001110011V : n110001110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001110011B := by
  change _ ∧ n1100011100110T.valid _ _ (n110001110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011100111T.valid _ _ (n110001110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011100110B := by funext i; fin_cases i <;> rfl
  have R : n110001110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011100110V,n1100011100111V⟩

def n11000111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110001110010T n110001110011T
theorem n11000111001V : n11000111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11000111001B := by
  change _ ∧ n110001110010T.valid _ _ (n11000111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110001110011T.valid _ _ (n11000111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11000111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110001110010B := by funext i; fin_cases i <;> rfl
  have R : n11000111001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110001110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110001110010V,n110001110011V⟩

def n1100011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11000111000T n11000111001T
theorem n1100011100V : n1100011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1100011100B := by
  change _ ∧ n11000111000T.valid _ _ (n1100011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11000111001T.valid _ _ (n1100011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1100011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11000111000B := by funext i; fin_cases i <;> rfl
  have R : n1100011100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11000111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000111000V,n11000111001V⟩

def n110001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011100T n1100011101T
theorem n110001110V : n110001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001110B := by
  change _ ∧ n1100011100T.valid _ _ (n110001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011101T.valid _ _ (n110001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011100B := by funext i; fin_cases i <;> rfl
  have R : n110001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011100V,n1100011101V⟩

def n1100011110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100011110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11000111100100T n11000111100101T
theorem n1100011110010V : n1100011110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1100011110010B := by
  change _ ∧ n11000111100100T.valid _ _ (n1100011110010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11000111100101T.valid _ _ (n1100011110010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1100011110010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11000111100100B := by funext i; fin_cases i <;> rfl
  have R : n1100011110010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11000111100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000111100100V,n11000111100101V⟩

def n110001111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011110010T n1100011110011T
theorem n110001111001V : n110001111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001111001B := by
  change _ ∧ n1100011110010T.valid _ _ (n110001111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011110011T.valid _ _ (n110001111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011110010B := by funext i; fin_cases i <;> rfl
  have R : n110001111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011110010V,n1100011110011V⟩

def n11000111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110001111000T n110001111001T
theorem n11000111100V : n11000111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11000111100B := by
  change _ ∧ n110001111000T.valid _ _ (n11000111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110001111001T.valid _ _ (n11000111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11000111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110001111000B := by funext i; fin_cases i <;> rfl
  have R : n11000111100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110001111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110001111000V,n110001111001V⟩

def n110001111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011110100T n1100011110101T
theorem n110001111010V : n110001111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001111010B := by
  change _ ∧ n1100011110100T.valid _ _ (n110001111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011110101T.valid _ _ (n110001111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011110100B := by funext i; fin_cases i <;> rfl
  have R : n110001111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011110100V,n1100011110101V⟩

def n110001111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011110110T n1100011110111T
theorem n110001111011V : n110001111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001111011B := by
  change _ ∧ n1100011110110T.valid _ _ (n110001111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011110111T.valid _ _ (n110001111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011110110B := by funext i; fin_cases i <;> rfl
  have R : n110001111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011110110V,n1100011110111V⟩

def n11000111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110001111010T n110001111011T
theorem n11000111101V : n11000111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11000111101B := by
  change _ ∧ n110001111010T.valid _ _ (n11000111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110001111011T.valid _ _ (n11000111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11000111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110001111010B := by funext i; fin_cases i <;> rfl
  have R : n11000111101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110001111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110001111010V,n110001111011V⟩

def n1100011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11000111100T n11000111101T
theorem n1100011110V : n1100011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1100011110B := by
  change _ ∧ n11000111100T.valid _ _ (n1100011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11000111101T.valid _ _ (n1100011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1100011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11000111100B := by funext i; fin_cases i <;> rfl
  have R : n1100011110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11000111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000111100V,n11000111101V⟩

def n110001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100011110T n1100011111T
theorem n110001111V : n110001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001111B := by
  change _ ∧ n1100011110T.valid _ _ (n110001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011111T.valid _ _ (n110001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100011110B := by funext i; fin_cases i <;> rfl
  have R : n110001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100011110V,n1100011111V⟩

def n11000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110001110T n110001111T
theorem n11000111V : n11000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11000111B := by
  change _ ∧ n110001110T.valid _ _ (n11000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110001111T.valid _ _ (n11000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110001110B := by funext i; fin_cases i <;> rfl
  have R : n11000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110001110V,n110001111V⟩

def n1100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11000110T n11000111T
theorem n1100011V : n1100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1100011B := by
  change _ ∧ n11000110T.valid _ _ (n1100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11000111T.valid _ _ (n1100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11000110B := by funext i; fin_cases i <;> rfl
  have R : n1100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000110V,n11000111V⟩

def n110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100010T n1100011T
theorem n110001V : n110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110001B := by
  change _ ∧ n1100010T.valid _ _ (n110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100011T.valid _ _ (n110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100010B := by funext i; fin_cases i <;> rfl
  have R : n110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100010V,n1100011V⟩

def n11000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110000T n110001T
theorem n11000V : n11000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11000B := by
  change _ ∧ n110000T.valid _ _ (n11000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110001T.valid _ _ (n11000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110000B := by funext i; fin_cases i <;> rfl
  have R : n11000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110000V,n110001V⟩

def n110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100100T n1100101T
theorem n110010V : n110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110010B := by
  change _ ∧ n1100100T.valid _ _ (n110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100101T.valid _ _ (n110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100100B := by funext i; fin_cases i <;> rfl
  have R : n110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100100V,n1100101V⟩

def n110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100110T n1100111T
theorem n110011V : n110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110011B := by
  change _ ∧ n1100110T.valid _ _ (n110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1100111T.valid _ _ (n110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100110B := by funext i; fin_cases i <;> rfl
  have R : n110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100110V,n1100111V⟩

def n11001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110010T n110011T
theorem n11001V : n11001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11001B := by
  change _ ∧ n110010T.valid _ _ (n11001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110011T.valid _ _ (n11001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110010B := by funext i; fin_cases i <;> rfl
  have R : n11001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110010V,n110011V⟩

def n1100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11000T n11001T
theorem n1100V : n1100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1100B := by
  change _ ∧ n11000T.valid _ _ (n1100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11001T.valid _ _ (n1100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11000B := by funext i; fin_cases i <;> rfl
  have R : n1100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11000V,n11001V⟩

def n1101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11010100T n11010101T
theorem n1101010V : n1101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1101010B := by
  change _ ∧ n11010100T.valid _ _ (n1101010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11010101T.valid _ _ (n1101010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1101010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11010100B := by funext i; fin_cases i <;> rfl
  have R : n1101010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11010100V,n11010101V⟩

def n110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1101010T n1101011T
theorem n110101V : n110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110101B := by
  change _ ∧ n1101010T.valid _ _ (n110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1101011T.valid _ _ (n110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1101010B := by funext i; fin_cases i <;> rfl
  have R : n110101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1101010V,n1101011V⟩

def n11010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,3072),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110100T n110101T
theorem n11010V : n11010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11010B := by
  change _ ∧ n110100T.valid _ _ (n11010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n110101T.valid _ _ (n11010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110100B := by funext i; fin_cases i <;> rfl
  have R : n11010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110100V,n110101V⟩

def n1101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11010T n11011T
theorem n1101V : n1101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1101B := by
  change _ ∧ n11010T.valid _ _ (n1101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11011T.valid _ _ (n1101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11010B := by funext i; fin_cases i <;> rfl
  have R : n1101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11010V,n11011V⟩

def n110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1100T n1101T
theorem n110V : n110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n110B := by
  change _ ∧ n1100T.valid _ _ (n110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1101T.valid _ _ (n110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1100B := by funext i; fin_cases i <;> rfl
  have R : n110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1100V,n1101V⟩

def n111000100001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100001111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001000011110T n1110001000011111T
theorem n111000100001111V : n111000100001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100001111B := by
  change _ ∧ n1110001000011110T.valid _ _ (n111000100001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001000011111T.valid _ _ (n111000100001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001000011110B := by funext i; fin_cases i <;> rfl
  have R : n111000100001111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001000011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000011110V,n1110001000011111V⟩

def n11100010000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100001110T n111000100001111T
theorem n11100010000111V : n11100010000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010000111B := by
  change _ ∧ n111000100001110T.valid _ _ (n11100010000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100001111T.valid _ _ (n11100010000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100001110B := by funext i; fin_cases i <;> rfl
  have R : n11100010000111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100001110V,n111000100001111V⟩

def n1110001000011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010000110T n11100010000111T
theorem n1110001000011V : n1110001000011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001000011B := by
  change _ ∧ n11100010000110T.valid _ _ (n1110001000011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010000111T.valid _ _ (n1110001000011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001000011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010000110B := by funext i; fin_cases i <;> rfl
  have R : n1110001000011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000110V,n11100010000111V⟩

def n111000100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001000010T n1110001000011T
theorem n111000100001V : n111000100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100001B := by
  change _ ∧ n1110001000010T.valid _ _ (n111000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001000011T.valid _ _ (n111000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001000010B := by funext i; fin_cases i <;> rfl
  have R : n111000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000010V,n1110001000011V⟩

def n11100010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100000T n111000100001T
theorem n11100010000V : n11100010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010000B := by
  change _ ∧ n111000100000T.valid _ _ (n11100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100001T.valid _ _ (n11100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100000B := by funext i; fin_cases i <;> rfl
  have R : n11100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100000V,n111000100001V⟩

def n111000100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2304,2560),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001000110T n1110001000111T
theorem n111000100011V : n111000100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100011B := by
  change _ ∧ n1110001000110T.valid _ _ (n111000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001000111T.valid _ _ (n111000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001000110B := by funext i; fin_cases i <;> rfl
  have R : n111000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000110V,n1110001000111V⟩

def n11100010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2304,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100010T n111000100011T
theorem n11100010001V : n11100010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010001B := by
  change _ ∧ n111000100010T.valid _ _ (n11100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100011T.valid _ _ (n11100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100010B := by funext i; fin_cases i <;> rfl
  have R : n11100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100010V,n111000100011V⟩

def n1110001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010000T n11100010001T
theorem n1110001000V : n1110001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001000B := by
  change _ ∧ n11100010000T.valid _ _ (n1110001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010001T.valid _ _ (n1110001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010000V,n11100010001V⟩

def n111000100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001001000T n1110001001001T
theorem n111000100100V : n111000100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100100B := by
  change _ ∧ n1110001001000T.valid _ _ (n111000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001001T.valid _ _ (n111000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001001000V,n1110001001001V⟩

def n111000100101001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2496,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100101001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001001010010010T n1110001001010010011T
theorem n111000100101001001V : n111000100101001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100101001001B := by
  change _ ∧ n1110001001010010010T.valid _ _ (n111000100101001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001010010011T.valid _ _ (n111000100101001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100101001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001001010010010B := by funext i; fin_cases i <;> rfl
  have R : n111000100101001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001001010010010V,n1110001001010010011V⟩

def n11100010010100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010010100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100101001000T n111000100101001001T
theorem n11100010010100100V : n11100010010100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010010100100B := by
  change _ ∧ n111000100101001000T.valid _ _ (n11100010010100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100101001001T.valid _ _ (n11100010010100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010010100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100101001000B := by funext i; fin_cases i <;> rfl
  have R : n11100010010100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100101001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100101001000V,n111000100101001001V⟩

def n1110001001010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2176),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010010100100T n11100010010100101T
theorem n1110001001010010V : n1110001001010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001001010010B := by
  change _ ∧ n11100010010100100T.valid _ _ (n1110001001010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010010100101T.valid _ _ (n1110001001010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001001010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010010100100B := by funext i; fin_cases i <;> rfl
  have R : n1110001001010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010010100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010010100100V,n11100010010100101V⟩

def n111000100101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001001010010T n1110001001010011T
theorem n111000100101001V : n111000100101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100101001B := by
  change _ ∧ n1110001001010010T.valid _ _ (n111000100101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001010011T.valid _ _ (n111000100101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001001010010B := by funext i; fin_cases i <;> rfl
  have R : n111000100101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001001010010V,n1110001001010011V⟩

def n11100010010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100101000T n111000100101001T
theorem n11100010010100V : n11100010010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010010100B := by
  change _ ∧ n111000100101000T.valid _ _ (n11100010010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100101001T.valid _ _ (n11100010010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100101000V,n111000100101001V⟩

def n1110001001010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010010100T n11100010010101T
theorem n1110001001010V : n1110001001010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001001010B := by
  change _ ∧ n11100010010100T.valid _ _ (n1110001001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010010101T.valid _ _ (n1110001001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010010100B := by funext i; fin_cases i <;> rfl
  have R : n1110001001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010010100V,n11100010010101V⟩

end HTTrees.Section8.CertJ2R1
