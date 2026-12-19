module

public import HTTrees.Section8PackedWitness
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101001100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1664,1728)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001100W : Witness := #[(1,132621494877),(2,2654425191),(7,288241359977),(8,288241359977),(9,288241359977)]
def n101101001100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001100W
theorem n101101001100V : n101101001100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101001100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101001100B) n101101001100W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44969023819895405060,9615949253069300131980,-52869243774422007000000,79425771465742281000000,-8825085718415809000000,-26475257155247427000000,8825085718415809000000,0,0,0,0,0,0,0,0,5969605158516917740000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101001101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1728,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001101W : Witness := #[(1,134189970761),(7,288603343080),(8,288603343080),(9,288603343080)]
def n101101001101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001101W
theorem n101101001101V : n101101001101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101001101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101001101B) n101101001101W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[28386064255848086580,9702492933709177000000,-61853179885562520000000,132542528326205400000000,-132542528326205400000000,114870191216044680000000,-70689348440642880000000,17672337110160720000000,0,0,0,0,0,0,0,5991695722470229780000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110100110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101001100T n101101001101T
theorem n10110100110V : n10110100110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110100110B := by
  change _ ∧ n101101001100T.valid _ _ (n10110100110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101001101T.valid _ _ (n10110100110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110100110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101001100B := by funext i; fin_cases i <;> rfl
  have R : n10110100110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101001100V,n101101001101V⟩

def n101101001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1664,1728)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001110W : Witness := #[(4,113342649618),(7,257771566921),(8,257771566921),(9,371114216539)]
def n101101001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001110W
theorem n101101001110V : n101101001110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101001110B) n101101001110W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[557655316823668360000,7193306859175437000000,-42931172225455591000000,30616999999969383000000,119949556354234871000000,-181183556354173637000000,96272980160974100000000,-19254596032194820000000,0,0,0,0,0,0,0,5908450063242772760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1728,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101001111W : Witness := #[(4,116518215888),(7,255654522741),(8,255654522741),(9,372172738629)]
def n101101001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101001111W
theorem n101101001111V : n101101001111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101101001111B) n101101001111W
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[520821457908218760000,7213824192845907000000,-50531685352410078000000,81148685352379461000000,-4259936306918301000000,-34184438215812279000000,11394812738604093000000,0,0,0,0,0,0,0,0,5925302624074128360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101001111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · funext g h
    fin_cases g <;> fin_cases h <;> decide +kernel
  · decide +kernel
  · intro g b
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110100111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101001110T n101101001111T
theorem n10110100111V : n10110100111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110100111B := by
  change _ ∧ n101101001110T.valid _ _ (n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101001111T.valid _ _ (n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101001110B := by funext i; fin_cases i <;> rfl
  have R : n10110100111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101001110V,n101101001111V⟩

def n1011010011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110100110T n10110100111T
theorem n1011010011V : n1011010011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011010011B := by
  change _ ∧ n10110100110T.valid _ _ (n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110100111T.valid _ _ (n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110100110B := by funext i; fin_cases i <;> rfl
  have R : n1011010011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110100111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110100110V,n10110100111V⟩

end HTTrees.Section8.CertJ5R1
