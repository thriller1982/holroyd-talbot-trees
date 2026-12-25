module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ7R4

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10111110110011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1792,2048),(3072,3584),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10111110110011W : Witness := #[(0,346503347970),(5,326748326015),(14,313887773148),(15,12860552867)]
def n10111110110011T : GridCover (Fin System.j7.ncut) Witness := .leaf n10111110110011W
theorem n10111110110011V : n10111110110011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n10111110110011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n10111110110011B) n10111110110011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,0,153085000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,-61234000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,0,0,153085000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[901601737529422327490,-4918557844998745000000,10004053497601255000000,-20008106995202510000000,40016213990405020000000,-20008106995202510000000,0,0,0,0,0,0,0,0,0,4997357014245604320000],#[1295353284658361327490,-4918557844998745000000,0,0,50020267488006275000000,-60024320985607530000000,20008106995202510000000,0,0,0,0,0,0,0,0,4997357014245604320000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n10111110110011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n10111110110011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111011010B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011010W : Witness := #[(0,5524373323),(2,461587893412),(12,532887733265)]
def n1011111011010T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111011010W
theorem n1011111011010V : n1011111011010T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111011010B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111011010B) n1011111011010W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0],#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111011010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111011011B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3072,3584),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011011W : Witness := #[(0,339389870168),(5,293045682726),(6,24839588127),(7,24839588127),(9,24839588127),(14,293045682726)]
def n1011111011011T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111011011W
theorem n1011111011011V : n1011111011011T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111011011B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111011011B) n1011111011011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1190673286628276688116,-4566497589415569790000,0,8972179668021942000000,8972179668021942000000,-8972179668021942000000,0,0,0,0,0,0,0,0,0,4665533427371409840000],#[1190673286628276688116,-4566497589415569790000,-760513669684359000000,9732693337706301000000,17944359336043884000000,-26916539004065826000000,8972179668021942000000,0,0,0,0,0,0,0,0,4665533427371409840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111011011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111011100B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,3840),(1536,2048),(3584,4096),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011100W : Witness := #[(0,5524373323),(2,461587893412),(12,532887733265)]
def n1011111011100T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111011100W
theorem n1011111011100V : n1011111011100T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111011100B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111011100B) n1011111011100W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-122468000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0],#[61195954319506592990,8709852797593416617360,-51129258384902816000000,97892542376247030000000,-65261694917498020000000,16315423729374505000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111011100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111011101B : GridBox (Fin System.j7.ncut) := fun i => (#[(3840,4096),(1536,2048),(3584,4096),(2048,2560)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111011101W : Witness := #[(0,339389870168),(5,293045682726),(6,24839588127),(7,24839588127),(9,24839588127),(14,293045682726)]
def n1011111011101T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111011101W
theorem n1011111011101V : n1011111011101T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111011101B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111011101B) n1011111011101W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,0,30617000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,30617000000,61234000000,-91851000000,30617000000,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1190673286628276688116,-4566497589415569790000,0,8972179668021942000000,8972179668021942000000,-8972179668021942000000,0,0,0,0,0,0,0,0,0,4665533427371409840000],#[1190673286628276688116,-4566497589415569790000,-760513669684359000000,9732693337706301000000,17944359336043884000000,-26916539004065826000000,8972179668021942000000,0,0,0,0,0,0,0,0,4665533427371409840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111011101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111101111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3584,4096),(2560,3072)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111101111W : Witness := #[(0,221947215659),(5,196936376927),(6,128060010163),(7,128060010163),(9,128060010163),(14,196936376927)]
def n101111101111T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111101111W
theorem n101111101111V : n101111101111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n101111101111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n101111101111B) n101111101111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[732186635844133808082,-2233185574935053510000,-6029601052373959000000,24118404209495836000000,-12059202104747918000000,0,0,0,0,0,0,0,0,0,0,3135392547234458680000],#[732186635844133808082,-2233185574935053510000,-3920813331160571000000,15980015435908489000000,-6029601052373959000000,0,0,0,0,0,0,0,0,0,0,3135392547234458680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111101111W 30617000000061234000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111101111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3072,3584),(1024,2048),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101111110W : Witness := #[(0,47642301550),(2,456942418555),(12,495415279895)]
def n101111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n101111110W
theorem n101111110V : n101111110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n101111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n101111110B) n101111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0],#[528006157194149609570,6465846453880671887900,-31514182844737210000000,45504388873635645000000,-15168129624545215000000,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n101111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n101111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111110B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1024,1536),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111110W : Witness := #[(0,17927488976),(2,130903056197),(5,2892273937),(6,281794968984),(7,281794968984),(9,281794968984),(15,2892273937)]
def n1011111110T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111110W
theorem n1011111110V : n1011111110T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111110B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111110B) n1011111110W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-61234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-61234000000,91851000000,0,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[157076736515912615742,-640411854971734285340,4184964373841807000000,88552751129129000000,-88552751129129000000,0,0,0,0,0,0,0,0,0,0,0],#[245629487645041615742,-640411854971734285340,4273517124970936000000,-17255433130766256000000,25706044193891126000000,-8539163814253999000000,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111110W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011111111B : GridBox (Fin System.j7.ncut) := fun i => (#[(3584,4096),(1536,2048),(3072,4096),(3072,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011111111W : Witness := #[(0,158357336312),(5,149377090261),(6,180962827722),(7,180962827722),(9,180962827722),(14,140654238414),(15,8722851847)]
def n1011111111T : GridCover (Fin System.j7.ncut) Witness := .leaf n1011111111W
theorem n1011111111V : n1011111111T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n1011111111B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n1011111111B) n1011111111W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[30617000000,30617000000,30617000000,30617000000,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14389990000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,30617000000,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-21125730000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,-30617000000,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26942960000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,-30617000000,183702000000,-183702000000,61234000000,0,0,0,0,0,0,0,0,0,0],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[395641291972756015926,-1336490627376290940000,-4573478372521037000000,18293913490084148000000,-9146956745042074000000,0,0,0,0,0,0,0,0,0,0,2239333625111147760000],#[662708846972355015926,-1336490627376290940000,-10114017268885511000000,32981409131490696000000,-27440870235126222000000,9146956745042074000000,0,0,0,0,0,0,0,0,0,2239333625111147760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n1011111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n1011111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11000B : GridBox (Fin System.j7.ncut) := fun i => (#[(2048,3072),(2048,4096),(0,2048),(0,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11000W : Witness := #[(0,115044247788),(12,884955752212)]
def n11000T : GridCover (Fin System.j7.ncut) Witness := .leaf n11000W
theorem n11000V : n11000T.valid (certificateCheck System.j7 3 atomColumns) (orderRequired System.j7) n11000B := by
  change LeafVerified System.j7 atomColumns (gridRows System.j7 3 n11000B) n11000W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0,0,0,0,-61234,26942960000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,-61234,26942960000,-61234000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[]]
  let Mat : Array (Row System.j7) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j7.groups → Fin 16 → Int := fun g h => (((#[#[1275021934517590002392,20321017699092631520000,-54189380530949608000000,27094690265474804000000,0,0,0,0,0,0,0,0,0,0,0,0],#[1275021934517590002392,20321017699092631520000,-54189380530949608000000,27094690265474804000000,0,0,0,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j7 _ n11000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j7 Mat n11000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ7R4
