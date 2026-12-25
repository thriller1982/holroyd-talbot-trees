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

def n101111010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111010W : Witness := #[(0,42933999455),(2,469896949918),(12,487169050627)]
def n101111010T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111010W
theorem n101111010V : n101111010T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n101111010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n101111010B) n101111010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0],#[475822883285925976282,6084909011340260200040,-30360129553501171000000,44746964469140577000000,-14915654823046859000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111010W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(2048,3072),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110110W : Witness := #[(0,16013920721),(2,133317686995),(3,1476640539),(6,283063917248),(7,283063917248),(9,283063917248)]
def n1011110110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110110W
theorem n1011110110V : n1011110110T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1011110110B) n1011110110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,-25105940000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5511060000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,0,30617000000,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[140415503505076574000,-425996089208202168900,4081787622725915000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[185625806887639574000,-425996089208202168900,4081787622725915000000,-17333135908764032000000,25999703863146048000000,-8666567954382016000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110110W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011110111000B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011110111000W : Witness := #[(0,23676733491),(2,346753820167),(5,16428646207),(7,123371036421),(8,123371036421),(9,123371036421),(10,123371036421),(12,103228008245),(15,16428646207)]
def n1011110111000T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011110111000W
theorem n1011110111000V : n1011110111000T.valid (certificateCheck System.j7 2 atomColumns) (orderRequired System.j7) n1011110111000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 2 n1011110111000B) n1011110111000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[-30617000000,-30617000000,-30617000000,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234,0,0,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,30617000000,0,0,0,-30617000000,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26636790000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,61234000000,91851000000,-153085000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected_bool _ _ Mat _ _
  · decide +kernel
  · decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[31024641263715156718,692348443460715041260,-6305812884717097000000,17197923992200109000000,-9870868413486341000000,3160531928437165000000,0,0,0,0,0,0,0,0,0,0],#[534020502183434156718,189352582540996041260,-8574076324059697000000,9140426087076876000000,15060901158466801000000,-14719731460232182000000,3777251022101757000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011110111000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011110111000W g h := by
      simp only [← compressedMomentsFast_eq]
      decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel


end HTTrees.Section8.CertJ7R3
