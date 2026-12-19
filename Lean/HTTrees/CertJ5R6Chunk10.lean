module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1011011111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111100W : Witness := #[(4,108694010964),(7,260870659357),(8,260870659357),(9,369564670321)]
def n1011011111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111100W
theorem n1011011111100V : n1011011111100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111100B) n1011011111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-91851000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[448509216221195668000,7163272004831943000000,-55909538842732883000000,118474846752835342000000,-81867346398853785000000,16639422668423940000000,26623846752927193000000,-28620423376448288000000,7987076977533269000000,0,0,0,0,0,0,5883779985833389640000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011011111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3552,3584),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011011111101W : Witness := #[(4,98975897182),(7,267349401879),(8,267349401879),(9,366325299061)]
def n1011011111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011011111101W
theorem n1011011111101V : n1011011111101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1011011111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1011011111101B) n1011011111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1011011111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[575810478299224234000,7100483271699363000000,-65483493098634744000000,169769422834629448000000,-194325732746617477000000,133997331241290782000000,-26681056461274784000000,-25461908406722568000000,11215781681350637000000,0,0,0,0,0,0,5832206474302331240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011011111101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011011111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3584),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101111110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011011111100T n1011011111101T
theorem n101101111110V : n101101111110T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n101101111110B := by
  change _ ∧ n1011011111100T.valid _ _ (n101101111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011011111101T.valid _ _ (n101101111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011011111100B := by funext i; fin_cases i <;> rfl
  have R : n101101111110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011011111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011011111100V,n1011011111101V⟩

end HTTrees.Section8.CertJ5R6
