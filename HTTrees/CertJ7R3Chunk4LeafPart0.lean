module

public import HTTrees.Section8ReplaySelectedBool

public import HTTrees.Section8ReplayMomentsFast

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101011011110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(2560,3072),(1024,1536)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101011011110W : Witness := #[(1,203745891143),(2,23314141719),(3,6643388886),(4,191574144563),(6,191574144563),(9,191574144563),(11,191574144563)]
def n101011011110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101011011110W
theorem n101011011110V : n101011011110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101011011110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101011011110B) n101011011110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[],#[0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[54395815711947060540,1972883325153240607820,-11017042091160119000000,17596276752256113000000,-5865425584085371000000,0,0,0,0,0,0,0,0,0,0,2120949902702578540000],#[257796453234609060540,1972883325153240607820,-16882467675245490000000,35192553504512226000000,-23461702336341484000000,5865425584085371000000,0,0,0,0,0,0,0,0,0,2120949902702578540000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101011011110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101011011110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1010110111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1010110111110W : Witness := #[(0,223496708),(2,479529749390),(12,520246753901)]
def n1010110111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1010110111110W
theorem n1010110111110V : n1010110111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1010110111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1010110111110B) n1010110111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[2445236342870258166,8159328745543818384200,-49031817119674038000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0],#[2445236342870258166,8159328745543818384200,-49031817119674038000000,95570369185121502000000,-63713579456747668000000,15928394864186917000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1010110111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1010110111110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10101101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,1792),(2560,3072),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10101101111110W : Witness := #[(0,6977774922),(2,149365633955),(6,278927665567),(7,272054071145),(9,278927665567),(11,6873594422),(15,6873594422)]
def n10101101111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n10101101111110W
theorem n10101101111110V : n10101101111110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n10101101111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n10101101111110B) n10101101111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-61234000000,183702000000,-61234000000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[77336728695167551252,-967858973974747070100,4783576455218609000000,210448840418374000000,210448840418374000000,-210448840418374000000,0,0,0,0,0,0,0,0,0,0],#[287785569113541551252,-967858973974747070100,4573127614800235000000,-24567540807902647000000,50818672339152286000000,-34580611027496104000000,8750377177083213000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10101101111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10101101111110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel


end HTTrees.Section8.CertJ7R3
