module

public import HTTrees.CertJ2R1Split2

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000100101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001001011010T n1110001001011011T
theorem n111000100101101V : n111000100101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100101101B := by
  change _ ∧ n1110001001011010T.valid _ _ (n111000100101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001011011T.valid _ _ (n111000100101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001001011010B := by funext i; fin_cases i <;> rfl
  have R : n111000100101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001001011010V,n1110001001011011V⟩

def n11100010010110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010010110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100101100T n111000100101101T
theorem n11100010010110V : n11100010010110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010010110B := by
  change _ ∧ n111000100101100T.valid _ _ (n11100010010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100101101T.valid _ _ (n11100010010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100101100V,n111000100101101V⟩

def n1110001001011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010010110T n11100010010111T
theorem n1110001001011V : n1110001001011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001001011B := by
  change _ ∧ n11100010010110T.valid _ _ (n1110001001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010010111T.valid _ _ (n1110001001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010010110B := by funext i; fin_cases i <;> rfl
  have R : n1110001001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010010110V,n11100010010111V⟩

def n111000100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001001010T n1110001001011T
theorem n111000100101V : n111000100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100101B := by
  change _ ∧ n1110001001010T.valid _ _ (n111000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001011T.valid _ _ (n111000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001001010B := by funext i; fin_cases i <;> rfl
  have R : n111000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001001010V,n1110001001011V⟩

def n11100010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100100T n111000100101T
theorem n11100010010V : n11100010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010010B := by
  change _ ∧ n111000100100T.valid _ _ (n11100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000100101T.valid _ _ (n11100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100100B := by funext i; fin_cases i <;> rfl
  have R : n11100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100100V,n111000100101V⟩

def n1110001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010010T n11100010011T
theorem n1110001001V : n1110001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001001B := by
  change _ ∧ n11100010010T.valid _ _ (n1110001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010011T.valid _ _ (n1110001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010010B := by funext i; fin_cases i <;> rfl
  have R : n1110001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010010V,n11100010011V⟩

def n111000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001000T n1110001001T
theorem n111000100V : n111000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000100B := by
  change _ ∧ n1110001000T.valid _ _ (n111000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001001T.valid _ _ (n111000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001000B := by funext i; fin_cases i <;> rfl
  have R : n111000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001000V,n1110001001V⟩

def n111000101000010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2240,2304),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010000101110T n1110001010000101111T
theorem n111000101000010111V : n111000101000010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000010111B := by
  change _ ∧ n1110001010000101110T.valid _ _ (n111000101000010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010000101111T.valid _ _ (n111000101000010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010000101110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000010111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010000101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000101110V,n1110001010000101111V⟩

def n11100010100001011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2240,2304),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100001011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000010110T n111000101000010111T
theorem n11100010100001011V : n11100010100001011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100001011B := by
  change _ ∧ n111000101000010110T.valid _ _ (n11100010100001011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000010111T.valid _ _ (n11100010100001011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100001011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000010110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100001011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000010110V,n111000101000010111V⟩

def n1110001010000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2176,2304),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100001010T n11100010100001011T
theorem n1110001010000101V : n1110001010000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010000101B := by
  change _ ∧ n11100010100001010T.valid _ _ (n1110001010000101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100001011T.valid _ _ (n1110001010000101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010000101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100001010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010000101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100001010V,n11100010100001011V⟩

def n111000101000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2176,2304),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010000100T n1110001010000101T
theorem n111000101000010V : n111000101000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000010B := by
  change _ ∧ n1110001010000100T.valid _ _ (n111000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010000101T.valid _ _ (n111000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010000100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000100V,n1110001010000101V⟩

def n111000101000011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2240,2304),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010000111100T n1110001010000111101T
theorem n111000101000011110V : n111000101000011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000011110B := by
  change _ ∧ n1110001010000111100T.valid _ _ (n111000101000011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010000111101T.valid _ _ (n111000101000011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010000111100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000011110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010000111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000111100V,n1110001010000111101V⟩

def n11100010100001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2240,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100001111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000011110T n111000101000011111T
theorem n11100010100001111V : n11100010100001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100001111B := by
  change _ ∧ n111000101000011110T.valid _ _ (n11100010100001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000011111T.valid _ _ (n11100010100001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000011110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000011110V,n111000101000011111V⟩

def n1110001010000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100001110T n11100010100001111T
theorem n1110001010000111V : n1110001010000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010000111B := by
  change _ ∧ n11100010100001110T.valid _ _ (n1110001010000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100001111T.valid _ _ (n1110001010000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100001110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100001110V,n11100010100001111V⟩

def n111000101000011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010000110T n1110001010000111T
theorem n111000101000011V : n111000101000011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000011B := by
  change _ ∧ n1110001010000110T.valid _ _ (n111000101000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010000111T.valid _ _ (n111000101000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010000110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000110V,n1110001010000111V⟩

def n11100010100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2176,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000010T n111000101000011T
theorem n11100010100001V : n11100010100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100001B := by
  change _ ∧ n111000101000010T.valid _ _ (n11100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000011T.valid _ _ (n11100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000010V,n111000101000011V⟩

def n1110001010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100000T n11100010100001T
theorem n1110001010000V : n1110001010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010000B := by
  change _ ∧ n11100010100000T.valid _ _ (n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100001T.valid _ _ (n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100000V,n11100010100001V⟩

def n111000101000100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2112),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001000010T n1110001010001000011T
theorem n111000101000100001V : n111000101000100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100001B := by
  change _ ∧ n1110001010001000010T.valid _ _ (n111000101000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001000011T.valid _ _ (n111000101000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001000010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001000010V,n1110001010001000011V⟩

def n11100010100010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2112),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100000T n111000101000100001T
theorem n11100010100010000V : n11100010100010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010000B := by
  change _ ∧ n111000101000100000T.valid _ _ (n11100010100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100001T.valid _ _ (n11100010100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100000V,n111000101000100001V⟩

def n11100010100010001101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2144,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010001101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100011010T n111000101000100011011T
theorem n11100010100010001101V : n11100010100010001101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010001101B := by
  change _ ∧ n111000101000100011010T.valid _ _ (n11100010100010001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100011011T.valid _ _ (n11100010100010001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100011010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010001101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100011010V,n111000101000100011011V⟩

def n1110001010001000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2112,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001000110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010001100T n11100010100010001101T
theorem n1110001010001000110V : n1110001010001000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001000110B := by
  change _ ∧ n11100010100010001100T.valid _ _ (n1110001010001000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010001101T.valid _ _ (n1110001010001000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010001100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010001100V,n11100010100010001101V⟩

def n11100010100010001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2720,2752),(2144,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010001111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100011110T n111000101000100011111T
theorem n11100010100010001111V : n11100010100010001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010001111B := by
  change _ ∧ n111000101000100011110T.valid _ _ (n11100010100010001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100011111T.valid _ _ (n11100010100010001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100011110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010001111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100011110V,n111000101000100011111V⟩

def n1110001010001000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2720,2752),(2112,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010001110T n11100010100010001111T
theorem n1110001010001000111V : n1110001010001000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001000111B := by
  change _ ∧ n11100010100010001110T.valid _ _ (n1110001010001000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010001111T.valid _ _ (n1110001010001000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010001110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001000111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010001110V,n11100010100010001111V⟩

def n111000101000100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2112,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001000110T n1110001010001000111T
theorem n111000101000100011V : n111000101000100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100011B := by
  change _ ∧ n1110001010001000110T.valid _ _ (n111000101000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001000111T.valid _ _ (n111000101000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001000110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001000110V,n1110001010001000111V⟩

def n11100010100010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2112,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100010T n111000101000100011T
theorem n11100010100010001V : n11100010100010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010001B := by
  change _ ∧ n111000101000100010T.valid _ _ (n11100010100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100011T.valid _ _ (n11100010100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100010V,n111000101000100011V⟩

def n1110001010001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010000T n11100010100010001T
theorem n1110001010001000V : n1110001010001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001000B := by
  change _ ∧ n11100010100010000T.valid _ _ (n1110001010001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010001T.valid _ _ (n1110001010001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010000V,n11100010100010001V⟩

def n111000101000100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2560,2624)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001001000T n1110001010001001001T
theorem n111000101000100100V : n111000101000100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100100B := by
  change _ ∧ n1110001010001001000T.valid _ _ (n111000101000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001001001T.valid _ _ (n111000101000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001001000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001001000V,n1110001010001001001V⟩

def n111000101000100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001001010T n1110001010001001011T
theorem n111000101000100101V : n111000101000100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100101B := by
  change _ ∧ n1110001010001001010T.valid _ _ (n111000101000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001001011T.valid _ _ (n111000101000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001001010V,n1110001010001001011V⟩

def n11100010100010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100100T n111000101000100101T
theorem n11100010100010010V : n11100010100010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010010B := by
  change _ ∧ n111000101000100100T.valid _ _ (n11100010100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100101T.valid _ _ (n11100010100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100100V,n111000101000100101V⟩

def n111000101000100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2560,2624)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001001100T n1110001010001001101T
theorem n111000101000100110V : n111000101000100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100110B := by
  change _ ∧ n1110001010001001100T.valid _ _ (n111000101000100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001001101T.valid _ _ (n111000101000100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001001100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001001100V,n1110001010001001101V⟩

def n111000101000100111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001001110T n1110001010001001111T
theorem n111000101000100111V : n111000101000100111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100111B := by
  change _ ∧ n1110001010001001110T.valid _ _ (n111000101000100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001001111T.valid _ _ (n111000101000100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001001110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001001110V,n1110001010001001111V⟩

def n11100010100010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100110T n111000101000100111T
theorem n11100010100010011V : n11100010100010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010011B := by
  change _ ∧ n111000101000100110T.valid _ _ (n11100010100010011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000100111T.valid _ _ (n11100010100010011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100110V,n111000101000100111V⟩

def n1110001010001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010010T n11100010100010011T
theorem n1110001010001001V : n1110001010001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001001B := by
  change _ ∧ n11100010100010010T.valid _ _ (n1110001010001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010011T.valid _ _ (n1110001010001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010010V,n11100010100010011V⟩

def n111000101000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001000T n1110001010001001T
theorem n111000101000100V : n111000101000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000100B := by
  change _ ∧ n1110001010001000T.valid _ _ (n111000101000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001001T.valid _ _ (n111000101000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001000V,n1110001010001001V⟩

def n111000101000101000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2048,2080),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010000000T n1110001010001010000001T
theorem n111000101000101000000V : n111000101000101000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101000000B := by
  change _ ∧ n1110001010001010000000T.valid _ _ (n111000101000101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010000001T.valid _ _ (n111000101000101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010000000V,n1110001010001010000001V⟩

def n11100010100010100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2048,2080),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101000000T n111000101000101000001T
theorem n11100010100010100000V : n11100010100010100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010100000B := by
  change _ ∧ n111000101000101000000T.valid _ _ (n11100010100010100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101000001T.valid _ _ (n11100010100010100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101000000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101000000V,n111000101000101000001V⟩

def n111000101000101000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2080,2112),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010000100T n1110001010001010000101T
theorem n111000101000101000010V : n111000101000101000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101000010B := by
  change _ ∧ n1110001010001010000100T.valid _ _ (n111000101000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010000101T.valid _ _ (n111000101000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010000100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010000100V,n1110001010001010000101V⟩

def n11100010100010100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2080,2112),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101000010T n111000101000101000011T
theorem n11100010100010100001V : n11100010100010100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010100001B := by
  change _ ∧ n111000101000101000010T.valid _ _ (n11100010100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101000011T.valid _ _ (n11100010100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101000010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101000010V,n111000101000101000011V⟩

def n1110001010001010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2048,2112),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010100000T n11100010100010100001T
theorem n1110001010001010000V : n1110001010001010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001010000B := by
  change _ ∧ n11100010100010100000T.valid _ _ (n1110001010001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010100001T.valid _ _ (n1110001010001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010100000V,n11100010100010100001V⟩

def n111000101000101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2112),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010000T n1110001010001010001T
theorem n111000101000101000V : n111000101000101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101000B := by
  change _ ∧ n1110001010001010000T.valid _ _ (n111000101000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010001T.valid _ _ (n111000101000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010000V,n1110001010001010001V⟩

def n111000101000101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2112),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010010T n1110001010001010011T
theorem n111000101000101001V : n111000101000101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101001B := by
  change _ ∧ n1110001010001010010T.valid _ _ (n111000101000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010011T.valid _ _ (n111000101000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010010V,n1110001010001010011V⟩

def n11100010100010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2112),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101000T n111000101000101001T
theorem n11100010100010100V : n11100010100010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010100B := by
  change _ ∧ n111000101000101000T.valid _ _ (n11100010100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101001T.valid _ _ (n11100010100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101000V,n111000101000101001V⟩

def n111000101000101010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2112,2144),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010100000T n1110001010001010100001T
theorem n111000101000101010000V : n111000101000101010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101010000B := by
  change _ ∧ n1110001010001010100000T.valid _ _ (n111000101000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010100001T.valid _ _ (n111000101000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010100000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010100000V,n1110001010001010100001V⟩

def n11100010100010101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2112,2144),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101010000T n111000101000101010001T
theorem n11100010100010101000V : n11100010100010101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010101000B := by
  change _ ∧ n111000101000101010000T.valid _ _ (n11100010100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101010001T.valid _ _ (n11100010100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101010000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101010000V,n111000101000101010001V⟩

def n111000101000101010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2144,2176),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010100100T n1110001010001010100101T
theorem n111000101000101010010V : n111000101000101010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101010010B := by
  change _ ∧ n1110001010001010100100T.valid _ _ (n111000101000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010100101T.valid _ _ (n111000101000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010100100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010100100V,n1110001010001010100101V⟩

def n11100010100010101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2144,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101010010T n111000101000101010011T
theorem n11100010100010101001V : n11100010100010101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010101001B := by
  change _ ∧ n111000101000101010010T.valid _ _ (n11100010100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101010011T.valid _ _ (n11100010100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101010010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101010010V,n111000101000101010011V⟩

def n1110001010001010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2112,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010101000T n11100010100010101001T
theorem n1110001010001010100V : n1110001010001010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001010100B := by
  change _ ∧ n11100010100010101000T.valid _ _ (n1110001010001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010101001T.valid _ _ (n1110001010001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010101000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010101000V,n11100010100010101001V⟩

def n11100010100010101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2720,2752),(2144,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101010110T n111000101000101010111T
theorem n11100010100010101011V : n11100010100010101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010101011B := by
  change _ ∧ n111000101000101010110T.valid _ _ (n11100010100010101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101010111T.valid _ _ (n11100010100010101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101010110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010101011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101010110V,n111000101000101010111V⟩

def n1110001010001010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2720,2752),(2112,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010101010T n11100010100010101011T
theorem n1110001010001010101V : n1110001010001010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001010101B := by
  change _ ∧ n11100010100010101010T.valid _ _ (n1110001010001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010101011T.valid _ _ (n1110001010001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010101010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010101010V,n11100010100010101011V⟩

def n111000101000101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2112,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010100T n1110001010001010101T
theorem n111000101000101010V : n111000101000101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101010B := by
  change _ ∧ n1110001010001010100T.valid _ _ (n111000101000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010101T.valid _ _ (n111000101000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010100V,n1110001010001010101V⟩

def n111000101000101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2112,2176),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010110T n1110001010001010111T
theorem n111000101000101011V : n111000101000101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101011B := by
  change _ ∧ n1110001010001010110T.valid _ _ (n111000101000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001010111T.valid _ _ (n111000101000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010110V,n1110001010001010111V⟩

def n11100010100010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2112,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101010T n111000101000101011T
theorem n11100010100010101V : n11100010100010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010101B := by
  change _ ∧ n111000101000101010T.valid _ _ (n11100010100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101011T.valid _ _ (n11100010100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101010V,n111000101000101011V⟩

def n1110001010001010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010100T n11100010100010101T
theorem n1110001010001010V : n1110001010001010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001010B := by
  change _ ∧ n11100010100010100T.valid _ _ (n1110001010001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010101T.valid _ _ (n1110001010001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010100V,n11100010100010101V⟩

def n111000101000101100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001011000T n1110001010001011001T
theorem n111000101000101100V : n111000101000101100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101100B := by
  change _ ∧ n1110001010001011000T.valid _ _ (n111000101000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001011001T.valid _ _ (n111000101000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001011000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001011000V,n1110001010001011001V⟩

def n111000101000101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001011010T n1110001010001011011T
theorem n111000101000101101V : n111000101000101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101101B := by
  change _ ∧ n1110001010001011010T.valid _ _ (n111000101000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001011011T.valid _ _ (n111000101000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001011010V,n1110001010001011011V⟩

def n11100010100010110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2112),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101100T n111000101000101101T
theorem n11100010100010110V : n11100010100010110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010110B := by
  change _ ∧ n111000101000101100T.valid _ _ (n11100010100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101101T.valid _ _ (n11100010100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101100V,n111000101000101101V⟩

def n111000101000101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001011100T n1110001010001011101T
theorem n111000101000101110V : n111000101000101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101110B := by
  change _ ∧ n1110001010001011100T.valid _ _ (n111000101000101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001011101T.valid _ _ (n111000101000101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001011100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001011100V,n1110001010001011101V⟩

def n111000101000101111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001011110T n1110001010001011111T
theorem n111000101000101111V : n111000101000101111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101111B := by
  change _ ∧ n1110001010001011110T.valid _ _ (n111000101000101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001011111T.valid _ _ (n111000101000101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001011110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001011110V,n1110001010001011111V⟩

def n11100010100010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000101110T n111000101000101111T
theorem n11100010100010111V : n11100010100010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010111B := by
  change _ ∧ n111000101000101110T.valid _ _ (n11100010100010111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101111T.valid _ _ (n11100010100010111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000101110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000101110V,n111000101000101111V⟩

def n1110001010001011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010110T n11100010100010111T
theorem n1110001010001011V : n1110001010001011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001011B := by
  change _ ∧ n11100010100010110T.valid _ _ (n1110001010001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100010111T.valid _ _ (n1110001010001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010110V,n11100010100010111V⟩

def n111000101000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001010T n1110001010001011T
theorem n111000101000101V : n111000101000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000101B := by
  change _ ∧ n1110001010001010T.valid _ _ (n111000101000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001011T.valid _ _ (n111000101000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001010V,n1110001010001011V⟩

def n11100010100010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2176),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000100T n111000101000101T
theorem n11100010100010V : n11100010100010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100010B := by
  change _ ∧ n111000101000100T.valid _ _ (n11100010100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000101T.valid _ _ (n11100010100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000100V,n111000101000101V⟩

def n111000101000110001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2208),(2656,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000110001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001100010010T n1110001010001100010011T
theorem n111000101000110001001V : n111000101000110001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000110001001B := by
  change _ ∧ n1110001010001100010010T.valid _ _ (n111000101000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001100010011T.valid _ _ (n111000101000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001100010010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001100010010V,n1110001010001100010011V⟩

def n11100010100011000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2208),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000110001000T n111000101000110001001T
theorem n11100010100011000100V : n11100010100011000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011000100B := by
  change _ ∧ n111000101000110001000T.valid _ _ (n11100010100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000110001001T.valid _ _ (n11100010100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000110001000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000110001000V,n111000101000110001001V⟩

def n1110001010001100010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2240),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001100010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100011000100T n11100010100011000101T
theorem n1110001010001100010V : n1110001010001100010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001100010B := by
  change _ ∧ n11100010100011000100T.valid _ _ (n1110001010001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011000101T.valid _ _ (n1110001010001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100011000100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100011000100V,n11100010100011000101V⟩

def n111000101000110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2240),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001100010T n1110001010001100011T
theorem n111000101000110001V : n111000101000110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000110001B := by
  change _ ∧ n1110001010001100010T.valid _ _ (n111000101000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001100011T.valid _ _ (n111000101000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001100010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001100010V,n1110001010001100011V⟩

def n11100010100011000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2240),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000110000T n111000101000110001T
theorem n11100010100011000V : n11100010100011000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011000B := by
  change _ ∧ n111000101000110000T.valid _ _ (n11100010100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000110001T.valid _ _ (n11100010100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000110000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000110000V,n111000101000110001V⟩

def n1110001010001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2304),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100011000T n11100010100011001T
theorem n1110001010001100V : n1110001010001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001100B := by
  change _ ∧ n11100010100011000T.valid _ _ (n1110001010001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011001T.valid _ _ (n1110001010001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100011000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100011000V,n11100010100011001V⟩

def n111000101000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001100T n1110001010001101T
theorem n111000101000110V : n111000101000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000110B := by
  change _ ∧ n1110001010001100T.valid _ _ (n111000101000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001101T.valid _ _ (n111000101000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001100V,n1110001010001101V⟩

def n111000101000111000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2208),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110000000T n1110001010001110000001T
theorem n111000101000111000000V : n111000101000111000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111000000B := by
  change _ ∧ n1110001010001110000000T.valid _ _ (n111000101000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110000001T.valid _ _ (n111000101000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110000000V,n1110001010001110000001V⟩

def n11100010100011100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2208),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111000000T n111000101000111000001T
theorem n11100010100011100000V : n11100010100011100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011100000B := by
  change _ ∧ n111000101000111000000T.valid _ _ (n11100010100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111000001T.valid _ _ (n11100010100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111000000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111000000V,n111000101000111000001V⟩

def n111000101000111000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2208,2240),(2688,2720)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110000100T n1110001010001110000101T
theorem n111000101000111000010V : n111000101000111000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111000010B := by
  change _ ∧ n1110001010001110000100T.valid _ _ (n111000101000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110000101T.valid _ _ (n111000101000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110000100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110000100V,n1110001010001110000101V⟩

def n11100010100011100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2208,2240),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111000010T n111000101000111000011T
theorem n11100010100011100001V : n11100010100011100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011100001B := by
  change _ ∧ n111000101000111000010T.valid _ _ (n11100010100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111000011T.valid _ _ (n11100010100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111000010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111000010V,n111000101000111000011V⟩

def n1110001010001110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2720),(2176,2240),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100011100000T n11100010100011100001T
theorem n1110001010001110000V : n1110001010001110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001110000B := by
  change _ ∧ n11100010100011100000T.valid _ _ (n1110001010001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011100001T.valid _ _ (n1110001010001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100011100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100011100000V,n11100010100011100001V⟩

def n111000101000111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2240),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110000T n1110001010001110001T
theorem n111000101000111000V : n111000101000111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111000B := by
  change _ ∧ n1110001010001110000T.valid _ _ (n111000101000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110001T.valid _ _ (n111000101000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110000V,n1110001010001110001V⟩

def n111000101000111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2240),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110010T n1110001010001110011T
theorem n111000101000111001V : n111000101000111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111001B := by
  change _ ∧ n1110001010001110010T.valid _ _ (n111000101000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110011T.valid _ _ (n111000101000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110010V,n1110001010001110011V⟩

def n11100010100011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2240),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111000T n111000101000111001T
theorem n11100010100011100V : n11100010100011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011100B := by
  change _ ∧ n111000101000111000T.valid _ _ (n11100010100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111001T.valid _ _ (n11100010100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111000V,n111000101000111001V⟩

def n111000101000111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2240,2304),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110100T n1110001010001110101T
theorem n111000101000111010V : n111000101000111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111010B := by
  change _ ∧ n1110001010001110100T.valid _ _ (n111000101000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110101T.valid _ _ (n111000101000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110100B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110100V,n1110001010001110101V⟩

def n111000101000111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2240,2304),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110110T n1110001010001110111T
theorem n111000101000111011V : n111000101000111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111011B := by
  change _ ∧ n1110001010001110110T.valid _ _ (n111000101000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001110111T.valid _ _ (n111000101000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110110V,n1110001010001110111V⟩

def n11100010100011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2240,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111010T n111000101000111011T
theorem n11100010100011101V : n11100010100011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011101B := by
  change _ ∧ n111000101000111010T.valid _ _ (n11100010100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111011T.valid _ _ (n11100010100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111010B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111010V,n111000101000111011V⟩

def n1110001010001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2752),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100011100T n11100010100011101T
theorem n1110001010001110V : n1110001010001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001110B := by
  change _ ∧ n11100010100011100T.valid _ _ (n1110001010001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011101T.valid _ _ (n1110001010001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100011100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100011100V,n11100010100011101V⟩

def n111000101000111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2176,2240),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001111010T n1110001010001111011T
theorem n111000101000111101V : n111000101000111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111101B := by
  change _ ∧ n1110001010001111010T.valid _ _ (n111000101000111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001111011T.valid _ _ (n111000101000111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001111010B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001111010V,n1110001010001111011V⟩

def n11100010100011110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2176,2240),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111100T n111000101000111101T
theorem n11100010100011110V : n11100010100011110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011110B := by
  change _ ∧ n111000101000111100T.valid _ _ (n11100010100011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111101T.valid _ _ (n11100010100011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111100V,n111000101000111101V⟩

def n111000101000111111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2240,2304),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001111110T n1110001010001111111T
theorem n111000101000111111V : n111000101000111111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111111B := by
  change _ ∧ n1110001010001111110T.valid _ _ (n111000101000111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001111111T.valid _ _ (n111000101000111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001111110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001111110V,n1110001010001111111V⟩

def n11100010100011111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2240,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000111110T n111000101000111111T
theorem n11100010100011111V : n11100010100011111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011111B := by
  change _ ∧ n111000101000111110T.valid _ _ (n11100010100011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111111T.valid _ _ (n11100010100011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000111110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000111110V,n111000101000111111V⟩

def n1110001010001111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100011110T n11100010100011111T
theorem n1110001010001111V : n1110001010001111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001111B := by
  change _ ∧ n11100010100011110T.valid _ _ (n1110001010001111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011111T.valid _ _ (n1110001010001111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100011110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100011110V,n11100010100011111V⟩

def n111000101000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010001110T n1110001010001111T
theorem n111000101000111V : n111000101000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000111B := by
  change _ ∧ n1110001010001110T.valid _ _ (n111000101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001111T.valid _ _ (n111000101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010001110B := by funext i; fin_cases i <;> rfl
  have R : n111000101000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010001110V,n1110001010001111V⟩

def n11100010100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000110T n111000101000111T
theorem n11100010100011V : n11100010100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100011B := by
  change _ ∧ n111000101000110T.valid _ _ (n11100010100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101000111T.valid _ _ (n11100010100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000110V,n111000101000111V⟩

def n1110001010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100010T n11100010100011T
theorem n1110001010001V : n1110001010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010001B := by
  change _ ∧ n11100010100010T.valid _ _ (n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100011T.valid _ _ (n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100010V,n11100010100011V⟩

def n111000101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010000T n1110001010001T
theorem n111000101000V : n111000101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101000B := by
  change _ ∧ n1110001010000T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010001T.valid _ _ (n111000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010000B := by funext i; fin_cases i <;> rfl
  have R : n111000101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010000V,n1110001010001V⟩

def n111000101001100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2816,2880)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010011001100T n1110001010011001101T
theorem n111000101001100110V : n111000101001100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101001100110B := by
  change _ ∧ n1110001010011001100T.valid _ _ (n111000101001100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010011001101T.valid _ _ (n111000101001100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101001100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010011001100B := by funext i; fin_cases i <;> rfl
  have R : n111000101001100110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010011001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010011001100V,n1110001010011001101V⟩

def n11100010100110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2112,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101001100110T n111000101001100111T
theorem n11100010100110011V : n11100010100110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100110011B := by
  change _ ∧ n111000101001100110T.valid _ _ (n11100010100110011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101001100111T.valid _ _ (n11100010100110011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100110011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101001100110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100110011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101001100110V,n111000101001100111V⟩

def n1110001010011001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010011001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100110010T n11100010100110011T
theorem n1110001010011001V : n1110001010011001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010011001B := by
  change _ ∧ n11100010100110010T.valid _ _ (n1110001010011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100110011T.valid _ _ (n1110001010011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100110010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100110010V,n11100010100110011V⟩

def n111000101001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010011000T n1110001010011001T
theorem n111000101001100V : n111000101001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101001100B := by
  change _ ∧ n1110001010011000T.valid _ _ (n111000101001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010011001T.valid _ _ (n111000101001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010011000B := by funext i; fin_cases i <;> rfl
  have R : n111000101001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010011000V,n1110001010011001V⟩

def n11100010100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2176),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101001100T n111000101001101T
theorem n11100010100110V : n11100010100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100110B := by
  change _ ∧ n111000101001100T.valid _ _ (n11100010100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101001101T.valid _ _ (n11100010100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101001100B := by funext i; fin_cases i <;> rfl
  have R : n11100010100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101001100V,n111000101001101V⟩

def n1110001010011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2752,2816),(2176,2304),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100111010T n11100010100111011T
theorem n1110001010011101V : n1110001010011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010011101B := by
  change _ ∧ n11100010100111010T.valid _ _ (n1110001010011101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100111011T.valid _ _ (n1110001010011101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010011101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100111010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010011101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100111010V,n11100010100111011V⟩

def n111000101001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010011100T n1110001010011101T
theorem n111000101001110V : n111000101001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101001110B := by
  change _ ∧ n1110001010011100T.valid _ _ (n111000101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010011101T.valid _ _ (n111000101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010011100B := by funext i; fin_cases i <;> rfl
  have R : n111000101001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010011100V,n1110001010011101V⟩

def n11100010100111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2176,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101001110T n111000101001111T
theorem n11100010100111V : n11100010100111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100111B := by
  change _ ∧ n111000101001110T.valid _ _ (n11100010100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101001111T.valid _ _ (n11100010100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101001110B := by funext i; fin_cases i <;> rfl
  have R : n11100010100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101001110V,n111000101001111V⟩

def n1110001010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100110T n11100010100111T
theorem n1110001010011V : n1110001010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010011B := by
  change _ ∧ n11100010100110T.valid _ _ (n1110001010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010100111T.valid _ _ (n1110001010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100110V,n11100010100111V⟩

def n111000101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010010T n1110001010011T
theorem n111000101001V : n111000101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101001B := by
  change _ ∧ n1110001010010T.valid _ _ (n111000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010011T.valid _ _ (n111000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010010B := by funext i; fin_cases i <;> rfl
  have R : n111000101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010010V,n1110001010011V⟩

def n11100010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2304),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101000T n111000101001T
theorem n11100010100V : n11100010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010100B := by
  change _ ∧ n111000101000T.valid _ _ (n11100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101001T.valid _ _ (n11100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101000V,n111000101001V⟩

def n111000101010000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2368),(2624,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100001010T n1110001010100001011T
theorem n111000101010000101V : n111000101010000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010000101B := by
  change _ ∧ n1110001010100001010T.valid _ _ (n111000101010000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100001011T.valid _ _ (n111000101010000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101010000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100001010V,n1110001010100001011V⟩

def n11100010101000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2368),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010000100T n111000101010000101T
theorem n11100010101000010V : n11100010101000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101000010B := by
  change _ ∧ n111000101010000100T.valid _ _ (n11100010101000010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101010000101T.valid _ _ (n11100010101000010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101000010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010101000010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101010000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010000100V,n111000101010000101V⟩

def n1110001010100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2432),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010101000010T n11100010101000011T
theorem n1110001010100001V : n1110001010100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010100001B := by
  change _ ∧ n11100010101000010T.valid _ _ (n1110001010100001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101000011T.valid _ _ (n1110001010100001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010100001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010101000010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010100001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101000010V,n11100010101000011V⟩

def n111000101010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2304,2432),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100000T n1110001010100001T
theorem n111000101010000V : n111000101010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010000B := by
  change _ ∧ n1110001010100000T.valid _ _ (n111000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100001T.valid _ _ (n111000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100000B := by funext i; fin_cases i <;> rfl
  have R : n111000101010000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100000V,n1110001010100001V⟩

def n111000101010001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2368),(2688,2752)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100011000T n1110001010100011001T
theorem n111000101010001100V : n111000101010001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010001100B := by
  change _ ∧ n1110001010100011000T.valid _ _ (n111000101010001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100011001T.valid _ _ (n111000101010001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100011000B := by funext i; fin_cases i <;> rfl
  have R : n111000101010001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100011000V,n1110001010100011001V⟩

def n11100010101000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2368),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010001100T n111000101010001101T
theorem n11100010101000110V : n11100010101000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101000110B := by
  change _ ∧ n111000101010001100T.valid _ _ (n11100010101000110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101010001101T.valid _ _ (n11100010101000110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101000110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010001100B := by funext i; fin_cases i <;> rfl
  have R : n11100010101000110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101010001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010001100V,n111000101010001101V⟩

def n1110001010100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2624,2688),(2304,2432),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010101000110T n11100010101000111T
theorem n1110001010100011V : n1110001010100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010100011B := by
  change _ ∧ n11100010101000110T.valid _ _ (n1110001010100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101000111T.valid _ _ (n1110001010100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010101000110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010100011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101000110V,n11100010101000111V⟩

def n111000101010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2304,2432),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100010T n1110001010100011T
theorem n111000101010001V : n111000101010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010001B := by
  change _ ∧ n1110001010100010T.valid _ _ (n111000101010001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100011T.valid _ _ (n111000101010001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100010B := by funext i; fin_cases i <;> rfl
  have R : n111000101010001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100010V,n1110001010100011V⟩

def n11100010101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2304,2432),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010000T n111000101010001T
theorem n11100010101000V : n11100010101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101000B := by
  change _ ∧ n111000101010000T.valid _ _ (n11100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101010001T.valid _ _ (n11100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010000B := by funext i; fin_cases i <;> rfl
  have R : n11100010101000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010000V,n111000101010001V⟩

def n111000101010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2432,2560),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100100T n1110001010100101T
theorem n111000101010010V : n111000101010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010010B := by
  change _ ∧ n1110001010100100T.valid _ _ (n111000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100101T.valid _ _ (n111000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100100B := by funext i; fin_cases i <;> rfl
  have R : n111000101010010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100100V,n1110001010100101V⟩

def n111000101010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2432,2560),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100110T n1110001010100111T
theorem n111000101010011V : n111000101010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010011B := by
  change _ ∧ n1110001010100110T.valid _ _ (n111000101010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010100111T.valid _ _ (n111000101010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100110B := by funext i; fin_cases i <;> rfl
  have R : n111000101010011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100110V,n1110001010100111V⟩

def n11100010101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2432,2560),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010010T n111000101010011T
theorem n11100010101001V : n11100010101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101001B := by
  change _ ∧ n111000101010010T.valid _ _ (n11100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101010011T.valid _ _ (n11100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010010B := by funext i; fin_cases i <;> rfl
  have R : n11100010101001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010010V,n111000101010011V⟩

def n1110001010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2304,2560),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010101000T n11100010101001T
theorem n1110001010100V : n1110001010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010100B := by
  change _ ∧ n11100010101000T.valid _ _ (n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101001T.valid _ _ (n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010101000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101000V,n11100010101001V⟩

def n111000101010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2432),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010101010T n1110001010101011T
theorem n111000101010101V : n111000101010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010101B := by
  change _ ∧ n1110001010101010T.valid _ _ (n111000101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010101011T.valid _ _ (n111000101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010101010B := by funext i; fin_cases i <;> rfl
  have R : n111000101010101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010101010V,n1110001010101011V⟩

def n11100010101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2432),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010100T n111000101010101T
theorem n11100010101010V : n11100010101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101010B := by
  change _ ∧ n111000101010100T.valid _ _ (n11100010101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101010101T.valid _ _ (n11100010101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010100B := by funext i; fin_cases i <;> rfl
  have R : n11100010101010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010100V,n111000101010101V⟩

def n1110001010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2560),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010101010T n11100010101011T
theorem n1110001010101V : n1110001010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010101B := by
  change _ ∧ n11100010101010T.valid _ _ (n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101011T.valid _ _ (n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010101010B := by funext i; fin_cases i <;> rfl
  have R : n1110001010101B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101010V,n11100010101011V⟩

def n111000101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2304,2560),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010100T n1110001010101T
theorem n111000101010V : n111000101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101010B := by
  change _ ∧ n1110001010100T.valid _ _ (n111000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010101T.valid _ _ (n111000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010100B := by funext i; fin_cases i <;> rfl
  have R : n111000101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100V,n1110001010101V⟩

def n111000101011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2432),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010111000T n1110001010111001T
theorem n111000101011100V : n111000101011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101011100B := by
  change _ ∧ n1110001010111000T.valid _ _ (n111000101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010111001T.valid _ _ (n111000101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010111000B := by funext i; fin_cases i <;> rfl
  have R : n111000101011100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010111000V,n1110001010111001V⟩

def n11100010101110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2432),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101011100T n111000101011101T
theorem n11100010101110V : n11100010101110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101110B := by
  change _ ∧ n111000101011100T.valid _ _ (n11100010101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101011101T.valid _ _ (n11100010101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101011100B := by funext i; fin_cases i <;> rfl
  have R : n11100010101110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101011100V,n111000101011101V⟩

def n1110001010111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2688,2816),(2304,2560),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010101110T n11100010101111T
theorem n1110001010111V : n1110001010111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010111B := by
  change _ ∧ n11100010101110T.valid _ _ (n1110001010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101111T.valid _ _ (n1110001010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010101110B := by funext i; fin_cases i <;> rfl
  have R : n1110001010111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101110V,n11100010101111V⟩

def n111000101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2304,2560),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010110T n1110001010111T
theorem n111000101011V : n111000101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101011B := by
  change _ ∧ n1110001010110T.valid _ _ (n111000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001010111T.valid _ _ (n111000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010110B := by funext i; fin_cases i <;> rfl
  have R : n111000101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010110V,n1110001010111V⟩

def n11100010101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2304,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101010T n111000101011T
theorem n11100010101V : n11100010101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010101B := by
  change _ ∧ n111000101010T.valid _ _ (n11100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101011T.valid _ _ (n11100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101010B := by funext i; fin_cases i <;> rfl
  have R : n11100010101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010V,n111000101011V⟩

def n1110001010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010100T n11100010101T
theorem n1110001010V : n1110001010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001010B := by
  change _ ∧ n11100010100T.valid _ _ (n1110001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010101T.valid _ _ (n1110001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010100V,n11100010101V⟩

def n111000101100000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2560,2624)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000000000T n1110001011000000001T
theorem n111000101100000000V : n111000101100000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100000000B := by
  change _ ∧ n1110001011000000000T.valid _ _ (n111000101100000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011000000001T.valid _ _ (n111000101100000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101100000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000000000V,n1110001011000000001V⟩

def n11100010110000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100000000T n111000101100000001T
theorem n11100010110000000V : n11100010110000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110000000B := by
  change _ ∧ n111000101100000000T.valid _ _ (n11100010110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100000001T.valid _ _ (n11100010110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100000000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100000000V,n111000101100000001V⟩

def n11100010110000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2112,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110000001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100000010T n111000101100000011T
theorem n11100010110000001V : n11100010110000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110000001B := by
  change _ ∧ n111000101100000010T.valid _ _ (n11100010110000001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100000011T.valid _ _ (n11100010110000001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110000001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100000010B := by funext i; fin_cases i <;> rfl
  have R : n11100010110000001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100000010V,n111000101100000011V⟩

def n1110001011000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110000000T n11100010110000001T
theorem n1110001011000000V : n1110001011000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011000000B := by
  change _ ∧ n11100010110000000T.valid _ _ (n1110001011000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110000001T.valid _ _ (n1110001011000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110000000B := by funext i; fin_cases i <;> rfl
  have R : n1110001011000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110000000V,n11100010110000001V⟩

end HTTrees.Section8.CertJ2R1
