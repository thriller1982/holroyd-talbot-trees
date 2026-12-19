module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101110001100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1152,1216)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001100W : Witness := #[(1,132621494877),(2,2654425191),(7,288241359977),(8,288241359977),(9,288241359977)]
def n101110001100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001100W
theorem n101110001100V : n101110001100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110001100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110001100B) n101110001100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110001100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44969023819895405060,9615949253069300131980,-52869243774422007000000,79425771465742281000000,-8825085718415809000000,-26475257155247427000000,8825085718415809000000,0,0,0,0,0,0,0,0,5969605158516917740000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110001101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1216,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001101W : Witness := #[(4,113342649618),(7,257771566921),(8,257771566921),(9,371114216539)]
def n101110001101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001101W
theorem n101110001101V : n101110001101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110001101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110001101B) n101110001101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,30617000000,183702000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,61234000000,153085000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110001101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[557655316823668360000,7193306859175437000000,-42931172225455591000000,30616999999969383000000,119949556354234871000000,-181183556354173637000000,96272980160974100000000,-19254596032194820000000,0,0,0,0,0,0,0,5908450063242772760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111000110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3776),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110001100T n101110001101T
theorem n10111000110V : n10111000110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111000110B := by
  change _ ∧ n101110001100T.valid _ _ (n10111000110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110001101T.valid _ _ (n10111000110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111000110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110001100B := by funext i; fin_cases i <;> rfl
  have R : n10111000110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110001101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110001100V,n101110001101V⟩

def n101110001110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1152,1216)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001110W : Witness := #[(1,12044929880),(6,329318356707),(8,329318356707),(9,329318356707)]
def n101110001110T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001110W
theorem n101110001110V : n101110001110T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110001110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110001110B) n101110001110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-275553000000,214319000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110001110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1706820102856632746400,-1717544380742762960000,-30248220381894657000000,90744661145683971000000,-110910141400280409000000,120992881527578628000000,-80661921018385752000000,20165480254596438000000,0,0,0,0,0,0,0,5368409936361300280000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101110001111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1216,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101110001111W : Witness := #[(4,37695425412),(6,308203049726),(8,308203049726),(9,345898475137)]
def n101110001111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101110001111W
theorem n101110001111V : n101110001111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101110001111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n101110001111B) n101110001111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n101110001111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1435098565315279240000,-1221902186126720280000,-20026626386730471000000,31771120839808587000000,29462879160191413000000,-41207373613269529000000,10590373613269529000000,0,0,0,0,0,0,0,0,5506994278900155080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101110001111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101110001111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10111000111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3776,3840),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111000111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101110001110T n101110001111T
theorem n10111000111V : n10111000111T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10111000111B := by
  change _ ∧ n101110001110T.valid _ _ (n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101110001111T.valid _ _ (n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101110001110B := by funext i; fin_cases i <;> rfl
  have R : n10111000111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101110001111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101110001110V,n101110001111V⟩

def n1011100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3712,3840),(1152,1280)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011100011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10111000110T n10111000111T
theorem n1011100011V : n1011100011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011100011B := by
  change _ ∧ n10111000110T.valid _ _ (n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10111000111T.valid _ _ (n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10111000110B := by funext i; fin_cases i <;> rfl
  have R : n1011100011B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10111000111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10111000110V,n10111000111V⟩

end HTTrees.Section8.CertJ5R1
