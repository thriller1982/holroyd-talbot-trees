module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011010110000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3232),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010110000W : Witness := #[(4,117001035888),(5,130920902168),(7,298972943464),(8,168052041296),(9,285053077184)]
def n1011010110000T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010110000W
theorem n1011010110000V : n1011010110000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010110000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011010110000B) n1011010110000W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[24966019598053760000,8150689241456336680000,-51197997393438528000000,104699661864975672000000,-78973415123177512000000,18337288124809240000000,30160836549370576000000,-32606213178471496000000,9153654610037288000000,0,0,0,0,0,0,4538284433354114560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010110000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010110001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3232,3264),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010110001W : Witness := #[(4,109064594596),(7,260623603603),(8,260623603603),(9,369688198199)]
def n1011010110001T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010110001W
theorem n1011010110001V : n1011010110001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010110001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011010110001B) n1011010110001W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[607277104475660920000,7165666345691217000000,-51216307921824038000000,70514564357595872000000,63272179206785379000000,-181099897028140528000000,158462409899622962000000,-67912461385552698000000,11318743564258783000000,0,0,0,0,0,0,5885746653414567160000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010110001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010110000T n1011010110001T
theorem n101101011000V : n101101011000T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011000B := by
  change _ ∧ n1011010110000T.valid _ _ (n101101011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010110001T.valid _ _ (n101101011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010110000B := by funext i; fin_cases i <;> rfl
  have R : n101101011000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011010110001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010110000V,n1011010110001V⟩

def n101101011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011001W : Witness := #[(4,115125332594),(5,143111438027),(7,304286924280),(8,161175486252),(9,276300818846)]
def n101101011001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011001W
theorem n101101011001V : n101101011001T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101011001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101011001B) n101101011001W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1073083924562880000,8225514869929609645000,-55290549312887420000000,134798970921927438000000,-169493830194432144000000,155850334822371040000000,-84497631758340434000000,17775854931288742000000,0,0,0,0,0,0,0,4398941128716150640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011000T n101101011001T
theorem n10110101100V : n10110101100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110101100B := by
  change _ ∧ n101101011000T.valid _ _ (n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011001T.valid _ _ (n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011000B := by funext i; fin_cases i <;> rfl
  have R : n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011000V,n101101011001V⟩

end HTTrees.Section8.CertJ5R1
