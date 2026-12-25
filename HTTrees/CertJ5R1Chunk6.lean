module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3456),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100110W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n101100110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101100110W
theorem n101100110V : n101100110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101100110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101100110B) n101100110W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[19322597014430088060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101100110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1280,1408)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001110W : Witness := #[(1,198721877727),(2,259410936762),(3,180622395171),(7,180622395171),(8,180622395171)]
def n1011001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011001110W
theorem n1011001110V : n1011001110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011001110B) n1011001110W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[19322597014430088060,3005322896622089580360,-14178078840959874000000,11060231745901014000000,22120463491802028000000,-22120463491802028000000,5530115872950507000000,0,0,0,0,0,0,0,0,2068651028324970060000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011001110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011110W : Witness := #[(1,125991819805),(2,54949499957),(7,273019560080),(8,273019560080),(9,273019560080)]
def n10110011110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110011110W
theorem n10110011110V : n10110011110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110011110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110011110B) n10110011110W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38155695871091912900,8497234822214801407460,-40112810514663331000000,25077119612908080000000,100308478451632320000000,-133744637935509760000000,58513279096785520000000,-8359039870969360000000,0,0,0,0,0,0,0,5658247858873760100000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110011110W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011111W : Witness := #[(4,123790362468),(7,250806425022),(8,250806425022),(9,374596787489)]
def n10110011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110011111W
theorem n10110011111V : n10110011111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110011111B) n10110011111W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[436470763145300360000,7260809531899287000000,-49863731417043583000000,80480731417043583000000,-15357880629797148000000,0,-22938059685101426000000,11469029842550713000000,0,0,0,0,0,0,0,5963895518126370760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1408,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011001111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110011110T n10110011111T
theorem n1011001111V : n1011001111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011001111B := by
  change _ ∧ n10110011110T.valid _ _ (n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110011111T.valid _ _ (n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110011110B := by funext i; fin_cases i <;> rfl
  have R : n1011001111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110011110V,n10110011111V⟩

def n101100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011001110T n1011001111T
theorem n101100111V : n101100111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101100111B := by
  change _ ∧ n1011001110T.valid _ _ (n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011001111T.valid _ _ (n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011001110B := by funext i; fin_cases i <;> rfl
  have R : n101100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011001110V,n1011001111V⟩

def n10110011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3328,3584),(1280,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101100110T n101100111T
theorem n10110011V : n10110011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110011B := by
  change _ ∧ n101100110T.valid _ _ (n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101100111T.valid _ _ (n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101100110B := by funext i; fin_cases i <;> rfl
  have R : n10110011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101100110V,n101100111V⟩

end HTTrees.Section8.CertJ5R1
