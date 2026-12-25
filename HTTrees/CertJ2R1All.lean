module

public import HTTrees.CertJ2R1Split4

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1111000010010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2112),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100100100100T n11110000100100100101T
theorem n1111000010010010010V : n1111000010010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010010010010B := by
  change _ ∧ n11110000100100100100T.valid _ _ (n1111000010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100100100101T.valid _ _ (n1111000010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100100100100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100100100100V,n11110000100100100101V⟩

def n111100001001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2112),(3008,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010010010010T n1111000010010010011T
theorem n111100001001001001V : n111100001001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001001001001B := by
  change _ ∧ n1111000010010010010T.valid _ _ (n111100001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010010010011T.valid _ _ (n111100001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010010010010B := by funext i; fin_cases i <;> rfl
  have R : n111100001001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010010010010V,n1111000010010010011V⟩

def n11110000100100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2112),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001001001000T n111100001001001001T
theorem n11110000100100100V : n11110000100100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100100100B := by
  change _ ∧ n111100001001001000T.valid _ _ (n11110000100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001001001001T.valid _ _ (n11110000100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001001001000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001001001000V,n111100001001001001V⟩

def n1111000010010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2176),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100100100T n11110000100100101T
theorem n1111000010010010V : n1111000010010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010010010B := by
  change _ ∧ n11110000100100100T.valid _ _ (n1111000010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100100101T.valid _ _ (n1111000010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100100100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100100100V,n11110000100100101V⟩

def n111100001001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(2944,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010010010T n1111000010010011T
theorem n111100001001001V : n111100001001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001001001B := by
  change _ ∧ n1111000010010010T.valid _ _ (n111100001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010010011T.valid _ _ (n111100001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010010010B := by funext i; fin_cases i <;> rfl
  have R : n111100001001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010010010V,n1111000010010011V⟩

def n11110000100100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001001000T n111100001001001T
theorem n11110000100100V : n11110000100100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100100B := by
  change _ ∧ n111100001001000T.valid _ _ (n11110000100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001001001T.valid _ _ (n11110000100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001001000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001001000V,n111100001001001V⟩

def n1111000010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100100T n11110000100101T
theorem n1111000010010V : n1111000010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010010B := by
  change _ ∧ n11110000100100T.valid _ _ (n1111000010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000100101T.valid _ _ (n1111000010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000100101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100100V,n11110000100101V⟩

def n111100001001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2816,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010010T n1111000010011T
theorem n111100001001V : n111100001001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001001B := by
  change _ ∧ n1111000010010T.valid _ _ (n111100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000010011T.valid _ _ (n111100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010010B := by funext i; fin_cases i <;> rfl
  have R : n111100001001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010010V,n1111000010011V⟩

def n11110000100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100001000T n111100001001T
theorem n11110000100V : n11110000100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000100B := by
  change _ ∧ n111100001000T.valid _ _ (n11110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001001T.valid _ _ (n11110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100001000B := by funext i; fin_cases i <;> rfl
  have R : n11110000100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100001000V,n111100001001V⟩

def n1111000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000100T n11110000101T
theorem n1111000010V : n1111000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000010B := by
  change _ ∧ n11110000100T.valid _ _ (n1111000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110000101T.valid _ _ (n1111000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000100B := by funext i; fin_cases i <;> rfl
  have R : n1111000010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000100V,n11110000101V⟩

def n111100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000010T n1111000011T
theorem n111100001V : n111100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100001B := by
  change _ ∧ n1111000010T.valid _ _ (n111100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111000011T.valid _ _ (n111100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000010B := by funext i; fin_cases i <;> rfl
  have R : n111100001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000010V,n1111000011V⟩

def n11110000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100000T n111100001T
theorem n11110000V : n11110000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110000B := by
  change _ ∧ n111100000T.valid _ _ (n11110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111100001T.valid _ _ (n11110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100000B := by funext i; fin_cases i <;> rfl
  have R : n11110000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100000V,n111100001V⟩

def n1111000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110000T n11110001T
theorem n1111000V : n1111000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111000B := by
  change _ ∧ n11110000T.valid _ _ (n1111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110001T.valid _ _ (n1111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110000B := by funext i; fin_cases i <;> rfl
  have R : n1111000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110000V,n11110001V⟩

def n111100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111000T n1111001T
theorem n111100V : n111100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111100B := by
  change _ ∧ n1111000T.valid _ _ (n111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111001T.valid _ _ (n111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111000B := by funext i; fin_cases i <;> rfl
  have R : n111100B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111000V,n1111001V⟩

def n111101000000000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2064),(3072,3088)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000000000000000T n1111010000000000000000001T
theorem n111101000000000000000000V : n111101000000000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000000000000000B := by
  change _ ∧ n1111010000000000000000000T.valid _ _ (n111101000000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000000000000000001T.valid _ _ (n111101000000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000000000000000B := by funext i; fin_cases i <;> rfl
  have R : n111101000000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000000000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000000000000000V,n1111010000000000000000001V⟩

def n11110100000000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2064),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000000000000000000T n111101000000000000000001T
theorem n11110100000000000000000V : n11110100000000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000000000000000B := by
  change _ ∧ n111101000000000000000000T.valid _ _ (n11110100000000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101000000000000000001T.valid _ _ (n11110100000000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100000000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000000000000000000B := by funext i; fin_cases i <;> rfl
  have R : n11110100000000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101000000000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000000000000000000V,n111101000000000000000001V⟩

def n1111010000000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3088),(2048,2080),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100000000000000000T n11110100000000000000001T
theorem n1111010000000000000000V : n1111010000000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000000000000000B := by
  change _ ∧ n11110100000000000000000T.valid _ _ (n1111010000000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110100000000000000001T.valid _ _ (n1111010000000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010000000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100000000000000000B := by funext i; fin_cases i <;> rfl
  have R : n1111010000000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110100000000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100000000000000000V,n11110100000000000000001V⟩

def n111101000000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2080),(3072,3104)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000000000000T n1111010000000000000001T
theorem n111101000000000000000V : n111101000000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000000000000B := by
  change _ ∧ n1111010000000000000000T.valid _ _ (n111101000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000000000000001T.valid _ _ (n111101000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000000000000B := by funext i; fin_cases i <;> rfl
  have R : n111101000000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000000000000V,n1111010000000000000001V⟩

def n11110100000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2080),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000000000000000T n111101000000000000001T
theorem n11110100000000000000V : n11110100000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000000000000B := by
  change _ ∧ n111101000000000000000T.valid _ _ (n11110100000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101000000000000001T.valid _ _ (n11110100000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000000000000000B := by funext i; fin_cases i <;> rfl
  have R : n11110100000000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101000000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000000000000000V,n111101000000000000001V⟩

def n1111010000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3104),(2048,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100000000000000T n11110100000000000001T
theorem n1111010000000000000V : n1111010000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000000000000B := by
  change _ ∧ n11110100000000000000T.valid _ _ (n1111010000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110100000000000001T.valid _ _ (n1111010000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100000000000000B := by funext i; fin_cases i <;> rfl
  have R : n1111010000000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110100000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100000000000000V,n11110100000000000001V⟩

def n111101000000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2112),(3072,3136)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000000000T n1111010000000000001T
theorem n111101000000000000V : n111101000000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000000000B := by
  change _ ∧ n1111010000000000000T.valid _ _ (n111101000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000000000001T.valid _ _ (n111101000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000000000B := by funext i; fin_cases i <;> rfl
  have R : n111101000000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000000000V,n1111010000000000001V⟩

def n11110100000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2112),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000000000000T n111101000000000001T
theorem n11110100000000000V : n11110100000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000000000B := by
  change _ ∧ n111101000000000000T.valid _ _ (n11110100000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101000000000001T.valid _ _ (n11110100000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000000000000B := by funext i; fin_cases i <;> rfl
  have R : n11110100000000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101000000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000000000000V,n111101000000000001V⟩

def n1111010000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3136),(2048,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100000000000T n11110100000000001T
theorem n1111010000000000V : n1111010000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000000000B := by
  change _ ∧ n11110100000000000T.valid _ _ (n1111010000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110100000000001T.valid _ _ (n1111010000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100000000000B := by funext i; fin_cases i <;> rfl
  have R : n1111010000000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110100000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100000000000V,n11110100000000001V⟩

def n111101000000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(3072,3200)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000000T n1111010000000001T
theorem n111101000000000V : n111101000000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000000B := by
  change _ ∧ n1111010000000000T.valid _ _ (n111101000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000000001T.valid _ _ (n111101000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000000B := by funext i; fin_cases i <;> rfl
  have R : n111101000000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000000V,n1111010000000001V⟩

def n111101000000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(3200,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000010T n1111010000000011T
theorem n111101000000001V : n111101000000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000001B := by
  change _ ∧ n1111010000000010T.valid _ _ (n111101000000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000000011T.valid _ _ (n111101000000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000010B := by funext i; fin_cases i <;> rfl
  have R : n111101000000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000010V,n1111010000000011V⟩

def n11110100000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2176),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000000000T n111101000000001T
theorem n11110100000000V : n11110100000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000000B := by
  change _ ∧ n111101000000000T.valid _ _ (n11110100000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101000000001T.valid _ _ (n11110100000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000000000B := by funext i; fin_cases i <;> rfl
  have R : n11110100000000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101000000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000000000V,n111101000000001V⟩

def n1111010000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100000000T n11110100000001T
theorem n1111010000000V : n1111010000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000000B := by
  change _ ∧ n11110100000000T.valid _ _ (n1111010000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110100000001T.valid _ _ (n1111010000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100000000B := by funext i; fin_cases i <;> rfl
  have R : n1111010000000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110100000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100000000V,n11110100000001V⟩

def n111101000000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000000T n1111010000001T
theorem n111101000000V : n111101000000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000000B := by
  change _ ∧ n1111010000000T.valid _ _ (n111101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000001T.valid _ _ (n111101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000000B := by funext i; fin_cases i <;> rfl
  have R : n111101000000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000000V,n1111010000001V⟩

def n111101000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(3328,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000010T n1111010000011T
theorem n111101000001V : n111101000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000001B := by
  change _ ∧ n1111010000010T.valid _ _ (n111101000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010000011T.valid _ _ (n111101000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000010B := by funext i; fin_cases i <;> rfl
  have R : n111101000001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010000011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000010V,n1111010000011V⟩

def n11110100000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2304),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000000T n111101000001T
theorem n11110100000V : n11110100000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000B := by
  change _ ∧ n111101000000T.valid _ _ (n11110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101000001T.valid _ _ (n11110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000000B := by funext i; fin_cases i <;> rfl
  have R : n11110100000B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101000001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000000V,n111101000001V⟩

def n1111010000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100000T n11110100001T
theorem n1111010000V : n1111010000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000B := by
  change _ ∧ n11110100000T.valid _ _ (n1111010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110100001T.valid _ _ (n1111010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100000B := by funext i; fin_cases i <;> rfl
  have R : n1111010000B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110100001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100000V,n11110100001V⟩

def n111101000B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101000T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010000T n1111010001T
theorem n111101000V : n111101000T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101000B := by
  change _ ∧ n1111010000T.valid _ _ (n111101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010001T.valid _ _ (n111101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010000B := by funext i; fin_cases i <;> rfl
  have R : n111101000B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010000V,n1111010001V⟩

def n111101001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101001T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010010T n1111010011T
theorem n111101001V : n111101001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101001B := by
  change _ ∧ n1111010010T.valid _ _ (n111101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111010011T.valid _ _ (n111101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010010B := by funext i; fin_cases i <;> rfl
  have R : n111101001B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111010011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010010V,n1111010011V⟩

def n11110100B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,2560),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111101000T n111101001T
theorem n11110100V : n11110100T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100B := by
  change _ ∧ n111101000T.valid _ _ (n11110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101001T.valid _ _ (n11110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111101000B := by funext i; fin_cases i <;> rfl
  have R : n11110100B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111101000V,n111101001V⟩

def n1111010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110100T n11110101T
theorem n1111010V : n1111010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010B := by
  change _ ∧ n11110100T.valid _ _ (n1111010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11110101T.valid _ _ (n1111010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110100B := by funext i; fin_cases i <;> rfl
  have R : n1111010B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110100V,n11110101V⟩

def n111101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111101T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1111010T n1111011T
theorem n111101V : n111101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111101B := by
  change _ ∧ n1111010T.valid _ _ (n111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111011T.valid _ _ (n111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1111010B := by funext i; fin_cases i <;> rfl
  have R : n111101B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1111010V,n1111011V⟩

def n11110B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,3072),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n111100T n111101T
theorem n11110V : n11110T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110B := by
  change _ ∧ n111100T.valid _ _ (n11110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111101T.valid _ _ (n11110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n111100B := by funext i; fin_cases i <;> rfl
  have R : n11110B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111100V,n111101V⟩

def n1111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n11110T n11111T
theorem n1111V : n1111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111B := by
  change _ ∧ n11110T.valid _ _ (n1111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11111T.valid _ _ (n1111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n11110B := by funext i; fin_cases i <;> rfl
  have R : n1111B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11110V,n11111V⟩

def n111B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(2048,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111T : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n1110T n1111T
theorem n111V : n111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n111B := by
  change _ ∧ n1110T.valid _ _ (n111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1111T.valid _ _ (n111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : n111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n1110B := by funext i; fin_cases i <;> rfl
  have R : n111B.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110V,n1111V⟩

def n11B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(2048,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11T : GridCover (Fin System.j2.ncut) Witness := .split (⟨2,by decide⟩ : Fin System.j2.ncut) n110T n111T
theorem n11V : n11T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11B := by
  change _ ∧ n110T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false) ∧ n111T.valid _ _ (n11B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true)
  have L : n11B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) false=n110B := by funext i; fin_cases i <;> rfl
  have R : n11B.halve (⟨2,by decide⟩ : Fin System.j2.ncut) true=n111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n110V,n111V⟩

def n1B : GridBox (Fin System.j2.ncut) := fun i => (#[(2048,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1T : GridCover (Fin System.j2.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j2.ncut) n10T n11T
theorem n1V : n1T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1B := by
  change _ ∧ n10T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false) ∧ n11T.valid _ _ (n1B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true)
  have L : n1B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) false=n10B := by funext i; fin_cases i <;> rfl
  have R : n1B.halve (⟨1,by decide⟩ : Fin System.j2.ncut) true=n11B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10V,n11V⟩

def nRootB : GridBox (Fin System.j2.ncut) := fun i => (#[(0,4096),(0,4096),(0,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def nRootT : GridCover (Fin System.j2.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j2.ncut) n0T n1T
theorem nRootV : nRootT.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) nRootB := by
  change _ ∧ n0T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false) ∧ n1T.valid _ _ (nRootB.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true)
  have L : nRootB.halve (⟨0,by decide⟩ : Fin System.j2.ncut) false=n0B := by funext i; fin_cases i <;> rfl
  have R : nRootB.halve (⟨0,by decide⟩ : Fin System.j2.ncut) true=n1B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n0V,n1V⟩

theorem verified : nRootT.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) (unitGrid System.j2) := by
  have E : unitGrid System.j2 = nRootB := by funext i; fin_cases i <;> rfl
  rw [E]
  exact nRootV

#print axioms verified

end HTTrees.Section8.CertJ2R1
