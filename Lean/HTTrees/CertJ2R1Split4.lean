module

public import HTTrees.CertJ2R1Split3

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000101100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000000T n1110001011000001T
theorem n111000101100000V : n111000101100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100000B := by
  change _ ∧ n1110001011000000T.valid _ _ (n111000101100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011000001T.valid _ _ (n111000101100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000000V,n1110001011000001V⟩

def n111000101100001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2752,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000010010T n1110001011000010011T
theorem n111000101100001001V : n111000101100001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100001001B := by
  change _ ∧ n1110001011000010010T.valid _ _ (n111000101100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011000010011T.valid _ _ (n111000101100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000010010B := by funext i; fin_cases i <;> rfl
  have R : n111000101100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011000010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000010010V,n1110001011000010011V⟩

def n11100010110000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100001000T n111000101100001001T
theorem n11100010110000100V : n11100010110000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110000100B := by
  change _ ∧ n111000101100001000T.valid _ _ (n11100010110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100001001T.valid _ _ (n11100010110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100001000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100001000V,n111000101100001001V⟩

def n11100010110000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2112,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100001010T n111000101100001011T
theorem n11100010110000101V : n11100010110000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110000101B := by
  change _ ∧ n111000101100001010T.valid _ _ (n11100010110000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100001011T.valid _ _ (n11100010110000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100001010B := by funext i; fin_cases i <;> rfl
  have R : n11100010110000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100001010V,n111000101100001011V⟩

def n1110001011000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110000100T n11100010110000101T
theorem n1110001011000010V : n1110001011000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011000010B := by
  change _ ∧ n11100010110000100T.valid _ _ (n1110001011000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110000101T.valid _ _ (n1110001011000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110000100B := by funext i; fin_cases i <;> rfl
  have R : n1110001011000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110000100V,n11100010110000101V⟩

def n111000101100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000010T n1110001011000011T
theorem n111000101100001V : n111000101100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100001B := by
  change _ ∧ n1110001011000010T.valid _ _ (n111000101100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011000011T.valid _ _ (n111000101100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000010B := by funext i; fin_cases i <;> rfl
  have R : n111000101100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000010V,n1110001011000011V⟩

def n11100010110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100000T n111000101100001T
theorem n11100010110000V : n11100010110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110000B := by
  change _ ∧ n111000101100000T.valid _ _ (n11100010110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100001T.valid _ _ (n11100010110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100000V,n111000101100001V⟩

def n11100010110001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2176,2240),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100011000T n111000101100011001T
theorem n11100010110001100V : n11100010110001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110001100B := by
  change _ ∧ n111000101100011000T.valid _ _ (n11100010110001100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100011001T.valid _ _ (n11100010110001100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110001100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100011000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110001100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100011000V,n111000101100011001V⟩

def n1110001011000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011000110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110001100T n11100010110001101T
theorem n1110001011000110V : n1110001011000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011000110B := by
  change _ ∧ n11100010110001100T.valid _ _ (n1110001011000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110001101T.valid _ _ (n1110001011000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110001100B := by funext i; fin_cases i <;> rfl
  have R : n1110001011000110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110001100V,n11100010110001101V⟩

def n111000101100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2176,2304),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000110T n1110001011000111T
theorem n111000101100011V : n111000101100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100011B := by
  change _ ∧ n1110001011000110T.valid _ _ (n111000101100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011000111T.valid _ _ (n111000101100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000110B := by funext i; fin_cases i <;> rfl
  have R : n111000101100011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000110V,n1110001011000111V⟩

def n11100010110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2176,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100010T n111000101100011T
theorem n11100010110001V : n11100010110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110001B := by
  change _ ∧ n111000101100010T.valid _ _ (n11100010110001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100011T.valid _ _ (n11100010110001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100010B := by funext i; fin_cases i <;> rfl
  have R : n11100010110001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100010V,n111000101100011V⟩

def n1110001011000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110000T n11100010110001T
theorem n1110001011000V : n1110001011000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011000B := by
  change _ ∧ n11100010110000T.valid _ _ (n1110001011000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110001T.valid _ _ (n1110001011000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110000B := by funext i; fin_cases i <;> rfl
  have R : n1110001011000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110000V,n11100010110001V⟩

def n111000101100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011001000T n1110001011001001T
theorem n111000101100100V : n111000101100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100100B := by
  change _ ∧ n1110001011001000T.valid _ _ (n111000101100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011001001T.valid _ _ (n111000101100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011001000B := by funext i; fin_cases i <;> rfl
  have R : n111000101100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011001000V,n1110001011001001V⟩

def n111000101100101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011001010T n1110001011001011T
theorem n111000101100101V : n111000101100101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100101B := by
  change _ ∧ n1110001011001010T.valid _ _ (n111000101100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011001011T.valid _ _ (n111000101100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101100101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011001010V,n1110001011001011V⟩

def n11100010110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100100T n111000101100101T
theorem n11100010110010V : n11100010110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110010B := by
  change _ ∧ n111000101100100T.valid _ _ (n11100010110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101100101T.valid _ _ (n11100010110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100100V,n111000101100101V⟩

def n1110001011001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110010T n11100010110011T
theorem n1110001011001V : n1110001011001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011001B := by
  change _ ∧ n11100010110010T.valid _ _ (n1110001011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110011T.valid _ _ (n1110001011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110010B := by funext i; fin_cases i <;> rfl
  have R : n1110001011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110010V,n11100010110011V⟩

def n111000101100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011000T n1110001011001T
theorem n111000101100V : n111000101100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101100B := by
  change _ ∧ n1110001011000T.valid _ _ (n111000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011001T.valid _ _ (n111000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011000B := by funext i; fin_cases i <;> rfl
  have R : n111000101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011000V,n1110001011001V⟩

def n111000101101000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2816,2880)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010000000T n1110001011010000001T
theorem n111000101101000000V : n111000101101000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101000000B := by
  change _ ∧ n1110001011010000000T.valid _ _ (n111000101101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010000001T.valid _ _ (n111000101101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010000000B := by funext i; fin_cases i <;> rfl
  have R : n111000101101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010000000V,n1110001011010000001V⟩

def n11100010110100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2112),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101000000T n111000101101000001T
theorem n11100010110100000V : n11100010110100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110100000B := by
  change _ ∧ n111000101101000000T.valid _ _ (n11100010110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101000001T.valid _ _ (n11100010110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101000000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101000000V,n111000101101000001V⟩

def n111000101101000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2112,2176),(2816,2880)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010000100T n1110001011010000101T
theorem n111000101101000010V : n111000101101000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101000010B := by
  change _ ∧ n1110001011010000100T.valid _ _ (n111000101101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010000101T.valid _ _ (n111000101101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010000100B := by funext i; fin_cases i <;> rfl
  have R : n111000101101000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010000100V,n1110001011010000101V⟩

def n11100010110100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2112,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101000010T n111000101101000011T
theorem n11100010110100001V : n11100010110100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110100001B := by
  change _ ∧ n111000101101000010T.valid _ _ (n11100010110100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101000011T.valid _ _ (n11100010110100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101000010B := by funext i; fin_cases i <;> rfl
  have R : n11100010110100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101000010V,n111000101101000011V⟩

def n1110001011010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110100000T n11100010110100001T
theorem n1110001011010000V : n1110001011010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011010000B := by
  change _ ∧ n11100010110100000T.valid _ _ (n1110001011010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110100001T.valid _ _ (n1110001011010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001011010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110100000V,n11100010110100001V⟩

def n11100010110100010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2880,2944),(2048,2112),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110100010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101000100T n111000101101000101T
theorem n11100010110100010V : n11100010110100010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110100010B := by
  change _ ∧ n111000101101000100T.valid _ _ (n11100010110100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101000101T.valid _ _ (n11100010110100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101000100V,n111000101101000101V⟩

def n1110001011010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2880,2944),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011010001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110100010T n11100010110100011T
theorem n1110001011010001V : n1110001011010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011010001B := by
  change _ ∧ n11100010110100010T.valid _ _ (n1110001011010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110100011T.valid _ _ (n1110001011010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001011010001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110100010V,n11100010110100011V⟩

def n111000101101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010000T n1110001011010001T
theorem n111000101101000V : n111000101101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101000B := by
  change _ ∧ n1110001011010000T.valid _ _ (n111000101101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010001T.valid _ _ (n111000101101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010000B := by funext i; fin_cases i <;> rfl
  have R : n111000101101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010000V,n1110001011010001V⟩

def n111000101101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010010T n1110001011010011T
theorem n111000101101001V : n111000101101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101001B := by
  change _ ∧ n1110001011010010T.valid _ _ (n111000101101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010011T.valid _ _ (n111000101101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010010V,n1110001011010011V⟩

def n11100010110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2176),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101000T n111000101101001T
theorem n11100010110100V : n11100010110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110100B := by
  change _ ∧ n111000101101000T.valid _ _ (n11100010110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101001T.valid _ _ (n11100010110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101000B := by funext i; fin_cases i <;> rfl
  have R : n11100010110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101000V,n111000101101001V⟩

def n1110001011010100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2880),(2176,2304),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011010100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110101000T n11100010110101001T
theorem n1110001011010100V : n1110001011010100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011010100B := by
  change _ ∧ n11100010110101000T.valid _ _ (n1110001011010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110101001T.valid _ _ (n1110001011010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110101000B := by funext i; fin_cases i <;> rfl
  have R : n1110001011010100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110101000V,n11100010110101001V⟩

def n111000101101010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2176,2304),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010100T n1110001011010101T
theorem n111000101101010V : n111000101101010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101010B := by
  change _ ∧ n1110001011010100T.valid _ _ (n111000101101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010101T.valid _ _ (n111000101101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010100B := by funext i; fin_cases i <;> rfl
  have R : n111000101101010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010100V,n1110001011010101V⟩

def n111000101101011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2176,2304),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010110T n1110001011010111T
theorem n111000101101011V : n111000101101011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101011B := by
  change _ ∧ n1110001011010110T.valid _ _ (n111000101101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011010111T.valid _ _ (n111000101101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010110B := by funext i; fin_cases i <;> rfl
  have R : n111000101101011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010110V,n1110001011010111V⟩

def n11100010110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2176,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101010T n111000101101011T
theorem n11100010110101V : n11100010110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110101B := by
  change _ ∧ n111000101101010T.valid _ _ (n11100010110101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101011T.valid _ _ (n11100010110101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101010B := by funext i; fin_cases i <;> rfl
  have R : n11100010110101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101010V,n111000101101011V⟩

def n1110001011010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,2944),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110100T n11100010110101T
theorem n1110001011010V : n1110001011010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011010B := by
  change _ ∧ n11100010110100T.valid _ _ (n1110001011010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110101T.valid _ _ (n1110001011010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110100B := by funext i; fin_cases i <;> rfl
  have R : n1110001011010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110100V,n11100010110101V⟩

def n111000101101100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2816,2944)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011000T n1110001011011001T
theorem n111000101101100V : n111000101101100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101100B := by
  change _ ∧ n1110001011011000T.valid _ _ (n111000101101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011001T.valid _ _ (n111000101101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011000B := by funext i; fin_cases i <;> rfl
  have R : n111000101101100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011000V,n1110001011011001V⟩

def n111000101101101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2056),(3064,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011011011011011010T n1110001011011011011011011011T
theorem n111000101101101101101101101V : n111000101101101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101101101101101101B := by
  change _ ∧ n1110001011011011011011011010T.valid _ _ (n111000101101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011011011011011011T.valid _ _ (n111000101101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011011011011011010V,n1110001011011011011011011011V⟩

def n11100010110110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2056),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101101101101101100T n111000101101101101101101101T
theorem n11100010110110110110110110V : n11100010110110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110110110110110110B := by
  change _ ∧ n111000101101101101101101100T.valid _ _ (n11100010110110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101101101101101101T.valid _ _ (n11100010110110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101101101101101100V,n111000101101101101101101101V⟩

def n1110001011011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2064),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110110110110110110T n11100010110110110110110111T
theorem n1110001011011011011011011V : n1110001011011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011011011011011011B := by
  change _ ∧ n11100010110110110110110110T.valid _ _ (n1110001011011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110110110110110111T.valid _ _ (n1110001011011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110110110110110110V,n11100010110110110110110111V⟩

def n111000101101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2064),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011011011011010T n1110001011011011011011011T
theorem n111000101101101101101101V : n111000101101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101101101101101B := by
  change _ ∧ n1110001011011011011011010T.valid _ _ (n111000101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011011011011011T.valid _ _ (n111000101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011011011011010V,n1110001011011011011011011V⟩

def n11100010110110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2064),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101101101101100T n111000101101101101101101T
theorem n11100010110110110110110V : n11100010110110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110110110110110B := by
  change _ ∧ n111000101101101101101100T.valid _ _ (n11100010110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101101101101101T.valid _ _ (n11100010110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101101101101100V,n111000101101101101101101V⟩

def n1110001011011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2080),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110110110110110T n11100010110110110110111T
theorem n1110001011011011011011V : n1110001011011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011011011011011B := by
  change _ ∧ n11100010110110110110110T.valid _ _ (n1110001011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110110110110111T.valid _ _ (n1110001011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110110110110110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110110110110110V,n11100010110110110110111V⟩

def n111000101101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2080),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011011011010T n1110001011011011011011T
theorem n111000101101101101101V : n111000101101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101101101101B := by
  change _ ∧ n1110001011011011011010T.valid _ _ (n111000101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011011011011T.valid _ _ (n111000101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011011011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011011011010V,n1110001011011011011011V⟩

def n11100010110110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2080),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101101101100T n111000101101101101101T
theorem n11100010110110110110V : n11100010110110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110110110110B := by
  change _ ∧ n111000101101101101100T.valid _ _ (n11100010110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101101101101T.valid _ _ (n11100010110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101101101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101101101100V,n111000101101101101101V⟩

def n1110001011011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2112),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110110110110T n11100010110110110111T
theorem n1110001011011011011V : n1110001011011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011011011011B := by
  change _ ∧ n11100010110110110110T.valid _ _ (n1110001011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110110110111T.valid _ _ (n1110001011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110110110110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110110110110V,n11100010110110110111V⟩

def n111000101101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2112),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011011010T n1110001011011011011T
theorem n111000101101101101V : n111000101101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101101101B := by
  change _ ∧ n1110001011011011010T.valid _ _ (n111000101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011011011T.valid _ _ (n111000101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011011010V,n1110001011011011011V⟩

def n11100010110110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2112),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101101100T n111000101101101101T
theorem n11100010110110110V : n11100010110110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110110110B := by
  change _ ∧ n111000101101101100T.valid _ _ (n11100010110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101101101T.valid _ _ (n11100010110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101101100V,n111000101101101101V⟩

def n1110001011011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2176),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110110110T n11100010110110111T
theorem n1110001011011011V : n1110001011011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011011011B := by
  change _ ∧ n11100010110110110T.valid _ _ (n1110001011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110110111T.valid _ _ (n1110001011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110110110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110110110V,n11100010110110111V⟩

def n111000101101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011011010T n1110001011011011T
theorem n111000101101101V : n111000101101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101101B := by
  change _ ∧ n1110001011011010T.valid _ _ (n111000101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011011T.valid _ _ (n111000101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011011010V,n1110001011011011V⟩

def n11100010110110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101101100T n111000101101101T
theorem n11100010110110V : n11100010110110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110110B := by
  change _ ∧ n111000101101100T.valid _ _ (n11100010110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101101T.valid _ _ (n11100010110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101101100V,n111000101101101V⟩

def n1110001011011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110110T n11100010110111T
theorem n1110001011011V : n1110001011011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011011B := by
  change _ ∧ n11100010110110T.valid _ _ (n1110001011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010110111T.valid _ _ (n1110001011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110110V,n11100010110111V⟩

def n111000101101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001011010T n1110001011011T
theorem n111000101101V : n111000101101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101101B := by
  change _ ∧ n1110001011010T.valid _ _ (n111000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011011T.valid _ _ (n111000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001011010B := by funext i; fin_cases i <;> rfl
  have R : n111000101101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001011010V,n1110001011011V⟩

def n11100010110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000101100T n111000101101T
theorem n11100010110V : n11100010110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010110B := by
  change _ ∧ n111000101100T.valid _ _ (n11100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101101T.valid _ _ (n11100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000101100B := by funext i; fin_cases i <;> rfl
  have R : n11100010110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101100V,n111000101101V⟩

def n1110001011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010110T n11100010111T
theorem n1110001011V : n1110001011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001011B := by
  change _ ∧ n11100010110T.valid _ _ (n1110001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100010111T.valid _ _ (n1110001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010110B := by funext i; fin_cases i <;> rfl
  have R : n1110001011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010110V,n11100010111V⟩

def n111000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001010T n1110001011T
theorem n111000101V : n111000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000101B := by
  change _ ∧ n1110001010T.valid _ _ (n111000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001011T.valid _ _ (n111000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001010B := by funext i; fin_cases i <;> rfl
  have R : n111000101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010V,n1110001011V⟩

def n11100010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000100T n111000101T
theorem n11100010V : n11100010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100010B := by
  change _ ∧ n111000100T.valid _ _ (n11100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000101T.valid _ _ (n11100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000100B := by funext i; fin_cases i <;> rfl
  have R : n11100010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000100V,n111000101V⟩

def n1110001100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100011000000T n11100011000001T
theorem n1110001100000V : n1110001100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001100000B := by
  change _ ∧ n11100011000000T.valid _ _ (n1110001100000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011000001T.valid _ _ (n1110001100000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001100000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100011000000B := by funext i; fin_cases i <;> rfl
  have R : n1110001100000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100011000000V,n11100011000001V⟩

def n111000110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100000T n1110001100001T
theorem n111000110000V : n111000110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110000B := by
  change _ ∧ n1110001100000T.valid _ _ (n111000110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100001T.valid _ _ (n111000110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100000B := by funext i; fin_cases i <;> rfl
  have R : n111000110000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100000V,n1110001100001V⟩

def n111000110001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2688),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100010010T n1110001100010011T
theorem n111000110001001V : n111000110001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110001001B := by
  change _ ∧ n1110001100010010T.valid _ _ (n111000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100010011T.valid _ _ (n111000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100010010B := by funext i; fin_cases i <;> rfl
  have R : n111000110001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100010010V,n1110001100010011V⟩

def n11100011000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2688),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000110001000T n111000110001001T
theorem n11100011000100V : n11100011000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011000100B := by
  change _ ∧ n111000110001000T.valid _ _ (n11100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000110001001T.valid _ _ (n11100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000110001000B := by funext i; fin_cases i <;> rfl
  have R : n11100011000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000110001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000110001000V,n111000110001001V⟩

def n111000110001010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2304,2432)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110001010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100010100T n1110001100010101T
theorem n111000110001010V : n111000110001010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110001010B := by
  change _ ∧ n1110001100010100T.valid _ _ (n111000110001010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100010101T.valid _ _ (n111000110001010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110001010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100010100B := by funext i; fin_cases i <;> rfl
  have R : n111000110001010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100010101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100010100V,n1110001100010101V⟩

def n111000110001011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2432,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110001011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100010110T n1110001100010111T
theorem n111000110001011V : n111000110001011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110001011B := by
  change _ ∧ n1110001100010110T.valid _ _ (n111000110001011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100010111T.valid _ _ (n111000110001011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110001011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100010110B := by funext i; fin_cases i <;> rfl
  have R : n111000110001011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100010110V,n1110001100010111V⟩

def n11100011000101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011000101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000110001010T n111000110001011T
theorem n11100011000101V : n11100011000101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011000101B := by
  change _ ∧ n111000110001010T.valid _ _ (n11100011000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000110001011T.valid _ _ (n11100011000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000110001010B := by funext i; fin_cases i <;> rfl
  have R : n11100011000101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000110001011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000110001010V,n111000110001011V⟩

def n1110001100010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2816),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001100010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100011000100T n11100011000101T
theorem n1110001100010V : n1110001100010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001100010B := by
  change _ ∧ n11100011000100T.valid _ _ (n1110001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011000101T.valid _ _ (n1110001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100011000100B := by funext i; fin_cases i <;> rfl
  have R : n1110001100010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100011000100V,n11100011000101V⟩

def n111000110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100010T n1110001100011T
theorem n111000110001V : n111000110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110001B := by
  change _ ∧ n1110001100010T.valid _ _ (n111000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100011T.valid _ _ (n111000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100010B := by funext i; fin_cases i <;> rfl
  have R : n111000110001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100010V,n1110001100011V⟩

def n11100011000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000110000T n111000110001T
theorem n11100011000V : n11100011000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011000B := by
  change _ ∧ n111000110000T.valid _ _ (n11100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000110001T.valid _ _ (n11100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000110000B := by funext i; fin_cases i <;> rfl
  have R : n11100011000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000110000V,n111000110001V⟩

def n111000110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2048,2304)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100100T n1110001100101T
theorem n111000110010V : n111000110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110010B := by
  change _ ∧ n1110001100100T.valid _ _ (n111000110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100101T.valid _ _ (n111000110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100100B := by funext i; fin_cases i <;> rfl
  have R : n111000110010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100100V,n1110001100101V⟩

def n111000110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100110T n1110001100111T
theorem n111000110011V : n111000110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110011B := by
  change _ ∧ n1110001100110T.valid _ _ (n111000110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001100111T.valid _ _ (n111000110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100110B := by funext i; fin_cases i <;> rfl
  have R : n111000110011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100110V,n1110001100111V⟩

def n11100011001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000110010T n111000110011T
theorem n11100011001V : n11100011001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011001B := by
  change _ ∧ n111000110010T.valid _ _ (n11100011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000110011T.valid _ _ (n11100011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000110010B := by funext i; fin_cases i <;> rfl
  have R : n11100011001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000110010V,n111000110011V⟩

def n1110001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100011000T n11100011001T
theorem n1110001100V : n1110001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001100B := by
  change _ ∧ n11100011000T.valid _ _ (n1110001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011001T.valid _ _ (n1110001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100011000B := by funext i; fin_cases i <;> rfl
  have R : n1110001100B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100011000V,n11100011001V⟩

def n111000110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001100T n1110001101T
theorem n111000110V : n111000110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000110B := by
  change _ ∧ n1110001100T.valid _ _ (n111000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001101T.valid _ _ (n111000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001100B := by funext i; fin_cases i <;> rfl
  have R : n111000110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001100V,n1110001101V⟩

def n111000111000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2688),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110000000T n1110001110000001T
theorem n111000111000000V : n111000111000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111000000B := by
  change _ ∧ n1110001110000000T.valid _ _ (n111000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110000001T.valid _ _ (n111000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110000000B := by funext i; fin_cases i <;> rfl
  have R : n111000111000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110000000V,n1110001110000001V⟩

def n111000111000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2688),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111000001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110000010T n1110001110000011T
theorem n111000111000001V : n111000111000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111000001B := by
  change _ ∧ n1110001110000010T.valid _ _ (n111000111000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110000011T.valid _ _ (n111000111000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110000010B := by funext i; fin_cases i <;> rfl
  have R : n111000111000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110000010V,n1110001110000011V⟩

def n11100011100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2688),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000111000000T n111000111000001T
theorem n11100011100000V : n11100011100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011100000B := by
  change _ ∧ n111000111000000T.valid _ _ (n11100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000111000001T.valid _ _ (n11100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000111000000B := by funext i; fin_cases i <;> rfl
  have R : n11100011100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000111000000V,n111000111000001V⟩

def n111000111000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2560,2688)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110000100T n1110001110000101T
theorem n111000111000010V : n111000111000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111000010B := by
  change _ ∧ n1110001110000100T.valid _ _ (n111000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110000101T.valid _ _ (n111000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110000100B := by funext i; fin_cases i <;> rfl
  have R : n111000111000010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110000100V,n1110001110000101V⟩

def n111000111000011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2688,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111000011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110000110T n1110001110000111T
theorem n111000111000011V : n111000111000011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111000011B := by
  change _ ∧ n1110001110000110T.valid _ _ (n111000111000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110000111T.valid _ _ (n111000111000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110000110B := by funext i; fin_cases i <;> rfl
  have R : n111000111000011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110000110V,n1110001110000111V⟩

def n11100011100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2688,2816),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000111000010T n111000111000011T
theorem n11100011100001V : n11100011100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011100001B := by
  change _ ∧ n111000111000010T.valid _ _ (n11100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000111000011T.valid _ _ (n11100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000111000010B := by funext i; fin_cases i <;> rfl
  have R : n11100011100001B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000111000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000111000010V,n111000111000011V⟩

def n1110001110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2688),(2560,2816),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100011100000T n11100011100001T
theorem n1110001110000V : n1110001110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110000B := by
  change _ ∧ n11100011100000T.valid _ _ (n1110001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011100001T.valid _ _ (n1110001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100011100000B := by funext i; fin_cases i <;> rfl
  have R : n1110001110000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100011100000V,n11100011100001V⟩

def n111000111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110000T n1110001110001T
theorem n111000111000V : n111000111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111000B := by
  change _ ∧ n1110001110000T.valid _ _ (n111000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110001T.valid _ _ (n111000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110000B := by funext i; fin_cases i <;> rfl
  have R : n111000111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110000V,n1110001110001V⟩

def n111000111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110010T n1110001110011T
theorem n111000111001V : n111000111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111001B := by
  change _ ∧ n1110001110010T.valid _ _ (n111000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110011T.valid _ _ (n111000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110010B := by funext i; fin_cases i <;> rfl
  have R : n111000111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110010V,n1110001110011V⟩

def n11100011100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,2816),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000111000T n111000111001T
theorem n11100011100V : n11100011100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011100B := by
  change _ ∧ n111000111000T.valid _ _ (n11100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000111001T.valid _ _ (n11100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000111000B := by funext i; fin_cases i <;> rfl
  have R : n11100011100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000111000V,n111000111001V⟩

def n111000111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110100T n1110001110101T
theorem n111000111010V : n111000111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111010B := by
  change _ ∧ n1110001110100T.valid _ _ (n111000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110101T.valid _ _ (n111000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110100B := by funext i; fin_cases i <;> rfl
  have R : n111000111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110100V,n1110001110101V⟩

def n111000111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110110T n1110001110111T
theorem n111000111011V : n111000111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111011B := by
  change _ ∧ n1110001110110T.valid _ _ (n111000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001110111T.valid _ _ (n111000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110110B := by funext i; fin_cases i <;> rfl
  have R : n111000111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110110V,n1110001110111V⟩

def n11100011101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2816,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000111010T n111000111011T
theorem n11100011101V : n11100011101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011101B := by
  change _ ∧ n111000111010T.valid _ _ (n11100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000111011T.valid _ _ (n11100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000111010B := by funext i; fin_cases i <;> rfl
  have R : n11100011101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000111010V,n111000111011V⟩

def n1110001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,2816),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100011100T n11100011101T
theorem n1110001110V : n1110001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001110B := by
  change _ ∧ n11100011100T.valid _ _ (n1110001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011101T.valid _ _ (n1110001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100011100B := by funext i; fin_cases i <;> rfl
  have R : n1110001110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100011100V,n11100011101V⟩

def n111000111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110001110T n1110001111T
theorem n111000111V : n111000111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000111B := by
  change _ ∧ n1110001110T.valid _ _ (n111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001111T.valid _ _ (n111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110001110B := by funext i; fin_cases i <;> rfl
  have R : n111000111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001110V,n1110001111V⟩

def n11100011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000110T n111000111T
theorem n11100011V : n11100011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100011B := by
  change _ ∧ n111000110T.valid _ _ (n11100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111000111T.valid _ _ (n11100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000110B := by funext i; fin_cases i <;> rfl
  have R : n11100011B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000110V,n111000111V⟩

def n1110001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100010T n11100011T
theorem n1110001V : n1110001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110001B := by
  change _ ∧ n11100010T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100011T.valid _ _ (n1110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100010B := by funext i; fin_cases i <;> rfl
  have R : n1110001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010V,n11100011V⟩

def n111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110000T n1110001T
theorem n111000V : n111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111000B := by
  change _ ∧ n1110000T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110001T.valid _ _ (n111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110000B := by funext i; fin_cases i <;> rfl
  have R : n111000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110000V,n1110001V⟩

def n111001100100100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2056),(3072,3080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001001001001001001000T n1110011001001001001001001001T
theorem n111001100100100100100100100V : n111001100100100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100100100100100B := by
  change _ ∧ n1110011001001001001001001000T.valid _ _ (n111001100100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001001001001001001T.valid _ _ (n111001100100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001001001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001001001001001001000V,n1110011001001001001001001001V⟩

def n11100110010010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2056),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100100100100100100T n111001100100100100100100101T
theorem n11100110010010010010010010V : n11100110010010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010010010010010B := by
  change _ ∧ n111001100100100100100100100T.valid _ _ (n11100110010010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100100100100100100101T.valid _ _ (n11100110010010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100100100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100100100100100100V,n111001100100100100100100101V⟩

def n1110011001001001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3064,3072),(2048,2064),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010010010010010010T n11100110010010010010010011T
theorem n1110011001001001001001001V : n1110011001001001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001001001001B := by
  change _ ∧ n11100110010010010010010010T.valid _ _ (n1110011001001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110010010010010010011T.valid _ _ (n1110011001001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110010010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010010010010010010V,n11100110010010010010010011V⟩

def n111001100100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2064),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001001001001001000T n1110011001001001001001001T
theorem n111001100100100100100100V : n111001100100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100100100100B := by
  change _ ∧ n1110011001001001001001000T.valid _ _ (n111001100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001001001001001T.valid _ _ (n111001100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001001001001001000V,n1110011001001001001001001V⟩

def n11100110010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2064),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100100100100100T n111001100100100100100101T
theorem n11100110010010010010010V : n11100110010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010010010010B := by
  change _ ∧ n111001100100100100100100T.valid _ _ (n11100110010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100100100100100101T.valid _ _ (n11100110010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100100100100100V,n111001100100100100100101V⟩

def n1110011001001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3056,3072),(2048,2080),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010010010010010T n11100110010010010010011T
theorem n1110011001001001001001V : n1110011001001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001001001B := by
  change _ ∧ n11100110010010010010010T.valid _ _ (n1110011001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110010010010010011T.valid _ _ (n1110011001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010010010010010V,n11100110010010010010011V⟩

def n111001100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2080),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001001001001000T n1110011001001001001001T
theorem n111001100100100100100V : n111001100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100100100B := by
  change _ ∧ n1110011001001001001000T.valid _ _ (n111001100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001001001001T.valid _ _ (n111001100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001001001001000V,n1110011001001001001001V⟩

def n11100110010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2080),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100100100100T n111001100100100100101T
theorem n11100110010010010010V : n11100110010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010010010B := by
  change _ ∧ n111001100100100100100T.valid _ _ (n11100110010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100100100100101T.valid _ _ (n11100110010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100100100100V,n111001100100100100101V⟩

def n1110011001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3040,3072),(2048,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010010010010T n11100110010010010011T
theorem n1110011001001001001V : n1110011001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001001B := by
  change _ ∧ n11100110010010010010T.valid _ _ (n1110011001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110010010010011T.valid _ _ (n1110011001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010010010010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010010010010V,n11100110010010010011V⟩

def n111001100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001001001000T n1110011001001001001T
theorem n111001100100100100V : n111001100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100100B := by
  change _ ∧ n1110011001001001000T.valid _ _ (n111001100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001001001T.valid _ _ (n111001100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001001001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001001001000V,n1110011001001001001V⟩

def n11100110010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2112),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100100100T n111001100100100101T
theorem n11100110010010010V : n11100110010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010010B := by
  change _ ∧ n111001100100100100T.valid _ _ (n11100110010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100100100101T.valid _ _ (n11100110010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100100100V,n111001100100100101V⟩

def n1110011001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3008,3072),(2048,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010010010T n11100110010010011T
theorem n1110011001001001V : n1110011001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001001B := by
  change _ ∧ n11100110010010010T.valid _ _ (n1110011001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110010010011T.valid _ _ (n1110011001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010010010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010010010V,n11100110010010011V⟩

def n111001100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001001000T n1110011001001001T
theorem n111001100100100V : n111001100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100100B := by
  change _ ∧ n1110011001001000T.valid _ _ (n111001100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001001T.valid _ _ (n111001100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001001000V,n1110011001001001V⟩

def n11100110010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2176),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100100T n111001100100101T
theorem n11100110010010V : n11100110010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010010B := by
  change _ ∧ n111001100100100T.valid _ _ (n11100110010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100100101T.valid _ _ (n11100110010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100100V,n111001100100101V⟩

def n1110011001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2944,3072),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010010T n11100110010011T
theorem n1110011001001V : n1110011001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001001B := by
  change _ ∧ n11100110010010T.valid _ _ (n1110011001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110010011T.valid _ _ (n1110011001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010010V,n11100110010011V⟩

def n111001100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011001000T n1110011001001T
theorem n111001100100V : n111001100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100100B := by
  change _ ∧ n1110011001000T.valid _ _ (n111001100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001001T.valid _ _ (n111001100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011001000B := by funext i; fin_cases i <;> rfl
  have R : n111001100100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011001000V,n1110011001001V⟩

def n11100110010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2304),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100100T n111001100101T
theorem n11100110010V : n11100110010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110010B := by
  change _ ∧ n111001100100T.valid _ _ (n11100110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001100101T.valid _ _ (n11100110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100100B := by funext i; fin_cases i <;> rfl
  have R : n11100110010B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100100V,n111001100101V⟩

def n1110011001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2816,3072),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110010T n11100110011T
theorem n1110011001V : n1110011001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011001B := by
  change _ ∧ n11100110010T.valid _ _ (n1110011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100110011T.valid _ _ (n1110011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110010B := by funext i; fin_cases i <;> rfl
  have R : n1110011001B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110010V,n11100110011V⟩

def n111001100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011000T n1110011001T
theorem n111001100V : n111001100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001100B := by
  change _ ∧ n1110011000T.valid _ _ (n111001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011001T.valid _ _ (n111001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011000B := by funext i; fin_cases i <;> rfl
  have R : n111001100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011000V,n1110011001V⟩

def n11100110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,2560),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001100T n111001101T
theorem n11100110V : n11100110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100110B := by
  change _ ∧ n111001100T.valid _ _ (n11100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001101T.valid _ _ (n11100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001100B := by funext i; fin_cases i <;> rfl
  have R : n11100110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001100V,n111001101V⟩

def n111001110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110011100T n1110011101T
theorem n111001110V : n111001110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001110B := by
  change _ ∧ n1110011100T.valid _ _ (n111001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011101T.valid _ _ (n111001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110011100B := by funext i; fin_cases i <;> rfl
  have R : n111001110B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110011100V,n1110011101V⟩

def n11100111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2560,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111001110T n111001111T
theorem n11100111V : n11100111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100111B := by
  change _ ∧ n111001110T.valid _ _ (n11100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001111T.valid _ _ (n11100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111001110B := by funext i; fin_cases i <;> rfl
  have R : n11100111B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111001110V,n111001111V⟩

def n1110011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2560,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100110T n11100111T
theorem n1110011V : n1110011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110011B := by
  change _ ∧ n11100110T.valid _ _ (n1110011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11100111T.valid _ _ (n1110011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100110B := by funext i; fin_cases i <;> rfl
  have R : n1110011B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100110V,n11100111V⟩

def n111001B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110010T n1110011T
theorem n111001V : n111001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111001B := by
  change _ ∧ n1110010T.valid _ _ (n111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110011T.valid _ _ (n111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110010B := by funext i; fin_cases i <;> rfl
  have R : n111001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110010V,n1110011V⟩

def n11100B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111000T n111001T
theorem n11100V : n11100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11100B := by
  change _ ∧ n111000T.valid _ _ (n11100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111001T.valid _ _ (n11100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111000B := by funext i; fin_cases i <;> rfl
  have R : n11100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000V,n111001V⟩

def n111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110100T n1110101T
theorem n111010V : n111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111010B := by
  change _ ∧ n1110100T.valid _ _ (n111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110101T.valid _ _ (n111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110100B := by funext i; fin_cases i <;> rfl
  have R : n111010B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110100V,n1110101V⟩

def n111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110110T n1110111T
theorem n111011V : n111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111011B := by
  change _ ∧ n1110110T.valid _ _ (n111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1110111T.valid _ _ (n111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110110B := by funext i; fin_cases i <;> rfl
  have R : n111011B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1110111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110110V,n1110111V⟩

def n11101B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111010T n111011T
theorem n11101V : n11101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11101B := by
  change _ ∧ n111010T.valid _ _ (n11101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111011T.valid _ _ (n11101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111010B := by funext i; fin_cases i <;> rfl
  have R : n11101B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111010V,n111011V⟩

def n1110B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,3072),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11100T n11101T
theorem n1110V : n1110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1110B := by
  change _ ∧ n11100T.valid _ _ (n1110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11101T.valid _ _ (n1110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11100B := by funext i; fin_cases i <;> rfl
  have R : n1110B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100V,n11101V⟩

def n111100000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2304,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100000001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000000010T n1111000000011T
theorem n111100000001V : n111100000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100000001B := by
  change _ ∧ n1111000000010T.valid _ _ (n111100000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000000011T.valid _ _ (n111100000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000000010B := by funext i; fin_cases i <;> rfl
  have R : n111100000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000000010V,n1111000000011V⟩

def n11110000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100000000T n111100000001T
theorem n11110000000V : n11110000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000000B := by
  change _ ∧ n111100000000T.valid _ _ (n11110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100000001T.valid _ _ (n11110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100000000B := by funext i; fin_cases i <;> rfl
  have R : n11110000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100000000V,n111100000001V⟩

def n1111000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000000T n11110000001T
theorem n1111000000V : n1111000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000000B := by
  change _ ∧ n11110000000T.valid _ _ (n1111000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000001T.valid _ _ (n1111000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000000B := by funext i; fin_cases i <;> rfl
  have R : n1111000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000000V,n11110000001V⟩

def n111100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000000T n1111000001T
theorem n111100000V : n111100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100000B := by
  change _ ∧ n1111000000T.valid _ _ (n111100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000001T.valid _ _ (n111100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000000B := by funext i; fin_cases i <;> rfl
  have R : n111100000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000000V,n1111000001V⟩

def n11110000100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001000000T n111100001000001T
theorem n11110000100000V : n11110000100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100000B := by
  change _ ∧ n111100001000000T.valid _ _ (n11110000100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001000001T.valid _ _ (n11110000100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001000000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001000000V,n111100001000001V⟩

def n1111000010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100000T n11110000100001T
theorem n1111000010000V : n1111000010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010000B := by
  change _ ∧ n11110000100000T.valid _ _ (n1111000010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100001T.valid _ _ (n1111000010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100000B := by funext i; fin_cases i <;> rfl
  have R : n1111000010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100000V,n11110000100001V⟩

def n111100001000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2560,2816)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010000T n1111000010001T
theorem n111100001000V : n111100001000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001000B := by
  change _ ∧ n1111000010000T.valid _ _ (n111100001000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010001T.valid _ _ (n111100001000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010000B := by funext i; fin_cases i <;> rfl
  have R : n111100001000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010000V,n1111000010001V⟩

def n1111000010010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3080),(2048,2064),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100100100100100100T n11110000100100100100100101T
theorem n1111000010010010010010010V : n1111000010010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010010010010010010B := by
  change _ ∧ n11110000100100100100100100T.valid _ _ (n1111000010010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100100100100100101T.valid _ _ (n1111000010010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100100100100100100V,n11110000100100100100100101V⟩

def n111100001001001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2064),(3056,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001001001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010010010010010010T n1111000010010010010010011T
theorem n111100001001001001001001V : n111100001001001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001001001001001001B := by
  change _ ∧ n1111000010010010010010010T.valid _ _ (n111100001001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010010010010010011T.valid _ _ (n111100001001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n111100001001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010010010010010010V,n1111000010010010010010011V⟩

def n11110000100100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2064),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001001001001001000T n111100001001001001001001T
theorem n11110000100100100100100V : n11110000100100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100100100100100B := by
  change _ ∧ n111100001001001001001000T.valid _ _ (n11110000100100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001001001001001001T.valid _ _ (n11110000100100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001001001001001000V,n111100001001001001001001V⟩

def n1111000010010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2080),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100100100100100T n11110000100100100100101T
theorem n1111000010010010010010V : n1111000010010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010010010010010B := by
  change _ ∧ n11110000100100100100100T.valid _ _ (n1111000010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100100100100101T.valid _ _ (n1111000010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100100100100100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100100100100100V,n11110000100100100100101V⟩

def n111100001001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2080),(3040,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010010010010010T n1111000010010010010011T
theorem n111100001001001001001V : n111100001001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001001001001001B := by
  change _ ∧ n1111000010010010010010T.valid _ _ (n111100001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010010010010011T.valid _ _ (n111100001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010010010010010B := by funext i; fin_cases i <;> rfl
  have R : n111100001001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010010010010010V,n1111000010010010010011V⟩

def n11110000100100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2080),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001001001001000T n111100001001001001001T
theorem n11110000100100100100V : n11110000100100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100100100100B := by
  change _ ∧ n111100001001001001000T.valid _ _ (n11110000100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001001001001001T.valid _ _ (n11110000100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001001001001000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001001001001000V,n111100001001001001001V⟩

end HTTrees.Section8.CertJ2R1
