module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11110101B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3584),(2560,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110101W : Witness := #[(0,274803970848),(4,241732009717),(11,241732009717),(14,230054800258),(15,11677209460)]
def n11110101T : GridCover (Fin System.j2.ncut) Witness := .leaf n11110101W
theorem n11110101V : n11110101T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110101B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11110101B) n11110101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1155475855498049849988,-4312042104089222000000,7401108941536006000000,0,0,0,0,0,0,0,0,0,0,0,0,3662665666139576720000],#[1512996977534869849988,-4312042104089222000000,61234000000,14802217882980161000000,-7401108941505389000000,0,0,0,0,0,0,0,0,0,0,3662665666139576720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11110101W 30617000000000000000000 122468000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11110101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3584,4096),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111011W : Witness := #[(0,260841109544),(4,246386296819),(11,246386296819),(14,197441491266),(15,48944805552)]
def n1111011T : GridCover (Fin System.j2.ncut) Witness := .leaf n1111011W
theorem n1111011V : n1111011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1111011B) n1111011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[756256146677404332588,1885902312391352000000,-7543609249676706000000,7543609249676706000000,0,0,0,0,0,0,0,0,0,0,0,3143434391807383440000],#[2254799258262988332588,-5657706937315971000000,30617000000,15087218499353412000000,-7543609249676706000000,0,0,0,0,0,0,0,0,0,0,3143434391807383440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1111011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1111011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11111B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,4096),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11111W : Witness := #[(0,302284420767),(4,232571859744),(11,232571859744),(14,232571859744)]
def n11111T : GridCover (Fin System.j2.ncut) Witness := .leaf n11111W
theorem n11111V : n11111T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11111B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11111B) n11111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[1594786508116120313904,-4747101753205287000000,7120652629782048000000,0,0,0,0,0,0,0,0,0,0,0,0,3702739367486664960000],#[1594786508116120313904,-4747101753205287000000,7120652629782048000000,0,0,0,0,0,0,0,0,0,0,0,0,3702739367486664960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11111W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ2R1
