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

def n111010011001111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(2304,2560),(2304,2560),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111010011001111W : Witness := #[(0,291912420596),(2,30755458565),(5,338666060420),(14,288563269605),(15,50102790815)]
def n111010011001111T : GridCover (Fin System.j7.ncut) Witness := .leaf n111010011001111W
theorem n111010011001111V : n111010011001111T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n111010011001111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n111010011001111B) n111010011001111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-214319000000,520489000000,-459255000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,153085000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-214319000000,520489000000,-459255000000,183702000000,-30617000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[86496006891695825720,5125644784964502025700,-30165176440752815000000,51844693859395700000000,-20737877543758280000000,0,0,0,0,0,0,0,0,0,0,4594169645258068200000],#[1620493153274550825720,5125644784964502025700,-71640931528269375000000,176271959121945380000000,-155534081578187100000000,62213632631274840000000,-10368938771879140000000,0,0,0,0,0,0,0,0,4594169645258068200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n111010011001111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n111010011001111W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R3
