module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,4096),(3072,4096),(3072,4096),(2048,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111111W : Witness := #[(0,368271314276),(5,315864342862),(14,299868648576),(15,15995694286)]
def n1111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1111111W
theorem n1111111V : n1111111T.valid (certificateCheck System.j7 5 atomColumns) (orderRequired System.j7) n1111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 5 n1111111B) n1111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1036993913316920286292,-5952748985794146000000,9670818585405854000000,0,0,0,0,0,0,0,0,0,0,0,0,4774160774994723840000],#[1526734085271382286292,-5952748985794146000000,0,19341637170811708000000,-9670818585405854000000,0,0,0,0,0,0,0,0,0,0,4774160774994723840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R6
