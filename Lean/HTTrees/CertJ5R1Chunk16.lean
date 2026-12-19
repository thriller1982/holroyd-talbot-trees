module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3520),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110100W : Witness := #[(4,129626242061),(7,246915838626),(8,246915838626),(9,376542080687)]
def n10110110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110100W
theorem n10110110100V : n10110110100T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110110100B) n10110110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,30617000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[368779539818958720000,7298515149956121000000,-41767877809242847000000,34585766653181637000000,94686633427728541000000,-132863455658940783000000,56887522271667331000000,-7559822231212242000000,0,0,0,0,0,0,0,5994866219884817080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110110101W : Witness := #[(4,131908471651),(7,245394352233),(8,245394352233),(9,377302823884)]
def n10110110101T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110110101W
theorem n10110110101V : n10110110101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n10110110101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n10110110101B) n10110110101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-61234000000,61234000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-91851000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n10110110101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[342307624079414520000,7313260635343572000000,-49118074970445233000000,83773716647014517000000,-27142402794251523000000,12115925029616001000000,-27142402794251523000000,11551880558856428000000,0,0,0,0,0,0,0,6006977890605342560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110110101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1664)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110110100T n10110110101T
theorem n1011011010V : n1011011010T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011010B := by
  change _ ∧ n10110110100T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110110101T.valid _ _ (n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110110100B := by funext i; fin_cases i <;> rfl
  have R : n1011011010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110110100V,n10110110101V⟩

def n1011011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1664,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011011W : Witness := #[(4,148500521414),(7,234332985724),(8,234332985724),(9,382833507138)]
def n1011011011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011011W
theorem n1011011011V : n1011011011T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n1011011011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 0 n1011011011B) n1011011011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20054135000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-25718280000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,-30617000000,214319000000,-214319000000,61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 0 n1011011011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[149854005375873280000,7420461868855854000000,-43047438143470248000000,52849943727161226000000,46175629296750482000000,-74873921392397314000000,23442426976088292000000,0,0,0,0,0,0,0,0,6095031013782955920000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3456,3584),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011011010T n1011011011T
theorem n101101101V : n101101101T.valid (certificateCheck System.j5 0 atomColumns) (orderRequired System.j5) n101101101B := by
  change _ ∧ n1011011010T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011011T.valid _ _ (n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011011010B := by funext i; fin_cases i <;> rfl
  have R : n101101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011010V,n1011011011V⟩

end HTTrees.Section8.CertJ5R1
