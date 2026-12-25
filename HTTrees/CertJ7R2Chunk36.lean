module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111010111011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2048,2560),(3584,4096),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010111011W : Witness := #[(0,353085443063),(5,323457278468),(14,317861173539),(15,5596104930)]
def n111010111011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010111011W
theorem n111010111011V : n111010111011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111010111011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111010111011B) n111010111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1242296190215006331254,-4820649828195244000000,0,19806582989770746000000,-9903291494885373000000,0,0,0,0,0,0,0,0,0,0,5060616886126652760000],#[1413632134856816331254,-4820649828195244000000,0,9903291494885373000000,9903291494885373000000,-9903291494885373000000,0,0,0,0,0,0,0,0,0,5060616886126652760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010111011W 30617000000000000000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(2560,3072),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110101111W : Witness := #[(0,309099385113),(5,345450307444),(14,301233827673),(15,44216479771)]
def n1110101111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110101111W
theorem n1110101111V : n1110101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1110101111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1110101111B) n1110101111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-183702000000,398021000000,-275553000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[358373734768997376104,5597995509645279000000,-31729956189038844000000,52883260315064740000000,-21153304126025896000000,0,0,0,0,0,0,0,0,0,0,4795895572969405320000],#[1712149695917704376104,5597995509645279000000,-63459912378077688000000,137496476819168324000000,-95189868567116532000000,21153304126025896000000,0,0,0,0,0,0,0,0,0,4795895572969405320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110101111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011000W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n111011000T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011000W
theorem n111011000V : n111011000T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111011000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111011000B) n111011000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011000W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110110010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,3584),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110010W : Witness := #[(2,130479649627),(4,92907139582),(6,120068811967),(9,120068811967),(10,129748367501),(11,249817179469),(14,27161672385),(16,129748367501)]
def n1110110010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110110010W
theorem n1110110010V : n1110110010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1110110010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1110110010B) n1110110010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,30617000000,122468000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[504223393757373010676,3852203198250938925060,-21206998069108072000000,26033502425149476000000,-4804114691189662000000,0,0,0,0,0,0,0,0,0,0,2498139639418624240000],#[504223393757373010676,2188985351427848925060,-29740611746854354000000,72460667899437696000000,-45542204380313694000000,8480261507183301000000,0,0,0,0,0,0,0,0,0,2498139639418624240000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110110010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110110010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3584,4096),(2048,3072),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110110011W : Witness := #[(0,241693140503),(5,110466437489),(10,179124661506),(11,179124661506),(14,110466437489),(16,179124661506)]
def n1110110011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1110110011W
theorem n1110110011V : n1110110011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1110110011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1110110011B) n1110110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[0,0,30617000000,0,0,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,30617000000,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[0,0,-30617000000,-30617000000,-6936031234,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,-6936031234,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[534871691184752532170,7079636066969649000000,-25319189961917521000000,19834930200588319000000,0,0,0,0,0,0,0,0,0,0,0,4610533552523555800000],#[534871691184752532170,315334233768223000000,-15172737212115382000000,41771969245905127000000,-19834930200588319000000,0,0,0,0,0,0,0,0,0,0,4610533552523555800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1110110011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011010W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n111011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011010W
theorem n111011010V : n111011010T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111011010B) n111011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(2048,3072),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011011W : Witness := #[(0,290069818564),(2,36788246759),(5,336570967338),(14,256666663276),(15,79904304062)]
def n111011011T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011011W
theorem n111011011V : n111011011T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111011011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111011011B) n111011011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[19465533750865980908,3515626334985481339020,-19483240862954789000000,30914379920962638000000,-10304793306987546000000,0,0,0,0,0,0,0,0,0,0,4086348879351071840000],#[2465895611217119980908,-6789166972002064660980,-19483240862954789000000,72133553148912822000000,-51523966534937730000000,10304793306987546000000,0,0,0,0,0,0,0,0,0,4086348879351071840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011100W : Witness := #[(0,33525848600),(2,485070328508),(12,481403822891)]
def n111011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011100W
theorem n111011100V : n111011100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111011100B) n111011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0],#[371549369902513492506,5744515767257159790240,-29366024288431805000000,44217422536361241000000,-14739140845453747000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(3072,4096),(3072,4096),(0,1024)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111011101W : Witness := #[(0,290069818564),(2,36788246759),(5,336570967338),(14,256666663276),(15,79904304062)]
def n111011101T : GridCover (Fin System.j7.ncut) Witness := .leaf n111011101W
theorem n111011101V : n111011101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n111011101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n111011101B) n111011101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,214319000000,-153085000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[19465533750865980908,3515626334985481339020,-19483240862954789000000,30914379920962638000000,-10304793306987546000000,0,0,0,0,0,0,0,0,0,0,4086348879351071840000],#[2465895611217119980908,-6789166972002064660980,-19483240862954789000000,72133553148912822000000,-51523966534937730000000,10304793306987546000000,0,0,0,0,0,0,0,0,0,4086348879351071840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111011101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(1024,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11101111W : Witness := #[(0,335091964811),(5,332454017594),(14,299644987103),(15,32809030491)]
def n11101111T : GridCover (Fin System.j7.ncut) Witness := .leaf n11101111W
theorem n11101111V : n11101111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n11101111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n11101111B) n11101111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[816593308120119643004,-5456005988143885000000,10178744656675498000000,0,0,0,0,0,0,0,0,0,0,0,0,4770599896468926520000],#[1821107394663066643004,-5456005988143885000000,-10178744656675498000000,40714978626701992000000,-20357489313350996000000,0,0,0,0,0,0,0,0,0,0,4770599896468926520000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11101111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R2
