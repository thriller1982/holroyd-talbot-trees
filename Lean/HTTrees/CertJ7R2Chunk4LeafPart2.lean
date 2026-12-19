module

public import HTTrees.Section8RowsFnCached
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n1001111111101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(1536,2048),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1001111111101W : Witness := #[(0,31357672849),(2,294532358126),(5,20434855102),(7,158310064705),(8,158310064705),(9,158310064705),(10,158310064705),(15,20434855102)]
def n1001111111101T : GridCover (Fin System.j7.ncut) Witness := .leaf n1001111111101W
theorem n1001111111101V : n1001111111101T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n1001111111101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n1001111111101B) n1001111111101W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,61234000000,61234000000,-61234000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[65992962139165784162,-961599964805328773720,4170717957670757000000,625653958657934000000,625653958657934000000,-625653958657934000000,0,0,0,0,0,0,0,0,0,0],#[691646920797099784162,-1587253923463262773720,-4271932627159345000000,10945266419461838000000,-1251307917315868000000,-625653958657934000000,625653958657934000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1001111111101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1001111111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n100111111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(1536,2048),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n100111111111W : Witness := #[(0,30638635224),(2,288482199399),(5,20368478027),(7,160035552331),(8,160035552331),(9,160035552331),(10,160035552331),(15,20368478027)]
def n100111111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n100111111111W
theorem n100111111111V : n100111111111T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n100111111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n100111111111B) n100111111111W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,30617000000,214319000000,-306170000000,122468000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[58938032115369804228,-820838805927397331780,3309029301528297000000,2494486767010636000000,-1247243383505318000000,0,0,0,0,0,0,0,0,0,0,0],#[682559723868028804228,-1444460497680056331780,-5243344326402839000000,14164968853705067000000,-6236216917526590000000,2494486767010636000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n100111111111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n100111111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10100B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(0,2048),(2048,4096),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10100W : Witness := #[(0,94295875423),(2,301901374859),(12,603802749718)]
def n10100T : GridCover (Fin System.j7.ncut) Witness := .leaf n10100W
theorem n10100V : n10100T.valid (certificateCheck System.j7 1 atomColumns) (orderRequired System.j7) n10100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 1 n10100B) n10100W
  rw [← gridRowsFnCached_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26024450000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26024450000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1045077594795432509988,9243314394072088657020,-27729943182174009000000,18486628788116006000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1045077594795432509988,9243314394072088657020,-27729943182174009000000,18486628788116006000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel


end HTTrees.Section8.CertJ7R2
