module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R3

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n10110100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1536,1792)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110100W : Witness := #[(1,214900481742),(2,226787494287),(3,186104007990),(7,186104007990),(8,186104007990)]
def n10110100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110100W
theorem n10110100V : n10110100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110100B) n10110100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,61234000000,30617000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[13425029216263904760,3887870404934082274860,-21546179350564071000000,34187678475778980000000,-11395892825259660000000,0,0,0,0,0,0,0,0,0,0,2237066736828236760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101010W : Witness := #[(0,8460830135),(2,394717127185),(5,298411021340),(7,298411021340)]
def n101101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101010W
theorem n101101010V : n101101010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101010B) n101101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[93774375520072790000,1268848783849363009300,-6187846197710415000000,9136450240366780000000,-9136450240366780000000,18272900480733560000000,-9136450240366780000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101010W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101100W : Witness := #[(2,403320658929),(3,3498394409),(5,293092078921),(7,296590473331),(8,3498394409)]
def n10110101100T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110101100W
theorem n10110101100V : n10110101100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110101100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110101100B) n10110101100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-244936000000,122468000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110101100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[48199653729158850000,1315040779550873801620,-6241393796002673000000,10151813938178757000000,-19232524460153984000000,45939104317977900000000,-36429952429521261000000,9080710521975227000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110101100W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110101100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011010W : Witness := #[(1,134922913661),(7,288359028780),(8,288359028780),(9,288359028780)]
def n101101011010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011010W
theorem n101101011010V : n101101011010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101011010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101011010B) n101101011010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,61234000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101011010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[18314461652601248580,9720197902401577000000,-52972130304943560000000,70629507073258080000000,35314753536629040000000,-105944260609887120000000,70629507073258080000000,-17657376768314520000000,0,0,0,0,0,0,0,5995435807931779780000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011010W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011010W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011011W : Witness := #[(4,118023307633),(5,113681882719),(7,292545089151),(8,178863206432),(9,296886514065)]
def n101101011011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011011W
theorem n101101011011V : n101101011011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101011011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n101101011011B) n101101011011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n101101011011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[5392528995306940000,8121358080303078640000,-48908499555514615000000,91121645517797860000000,-55028390726469316000000,18424420962106553000000,-5476254791328544000000,0,0,0,0,0,0,0,0,4726682688586614600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011010T n101101011011T
theorem n10110101101V : n10110101101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110101101B := by
  change _ ∧ n101101011010T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011011T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011010B := by funext i; fin_cases i <;> rfl
  have R : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011010V,n101101011011V⟩

def n1011010110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101100T n10110101101T
theorem n1011010110V : n1011010110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010110B := by
  change _ ∧ n10110101100T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101101T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101100B := by funext i; fin_cases i <;> rfl
  have R : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101100V,n10110101101V⟩

def n10110101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101110W : Witness := #[(0,4247486942),(2,403781006075),(5,295985753492),(7,295985753492)]
def n10110101110T : GridCover (Fin System.j5.ncut) Witness := .leaf n10110101110W
theorem n10110101110V : n10110101110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110101110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n10110101110B) n10110101110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-336787000000,214319000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n10110101110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[47076401388563468000,1239776649266778233500,-5761828566330853000000,9062195814664564000000,-18124391629329128000000,45310979073322820000000,-36248783258658256000000,9062195814664564000000,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n10110101110W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n10110101110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3296),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111100W : Witness := #[(2,268654786466),(4,34042461648),(5,245421200685),(7,302893830308),(8,57472629623),(9,91515091270)]
def n1011010111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111100W
theorem n1011010111100V : n1011010111100T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011010111100B) n1011010111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-30617000000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011010111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[34592365456254640000,3694738468517812101480,-21922112263101095000000,46875963117705261000000,-65815808780381518000000,101452143492130419000000,-94889088384163936000000,45326223964453981000000,-9273700402540036000000,0,0,0,0,0,0,1456997125695066800000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010111101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3296,3328),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111101W : Witness := #[(4,110882971211),(5,131739859613),(7,303324639064),(8,171584779451),(9,282467750662)]
def n1011010111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111101W
theorem n1011010111101V : n1011010111101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011010111101B) n1011010111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,214319000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011010111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[24965547867547980000,8217838322685976280000,-53489152032719765000000,122042743496861275000000,-138384333632691088000000,130052483266675695000000,-92058673008836780000000,39846671680525083000000,-8648315122018454000000,0,0,0,0,0,0,4497123863449596080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111101W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010111100T n1011010111101T
theorem n101101011110V : n101101011110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101011110B := by
  change _ ∧ n1011010111100T.valid _ _ (n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111101T.valid _ _ (n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010111100B := by funext i; fin_cases i <;> rfl
  have R : n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011010111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010111100V,n1011010111101V⟩

def n1011010111110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3296),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111110W : Witness := #[(0,48605596947),(2,292685975461),(4,60371686805),(5,268982526991),(7,268982526991),(9,60371686805)]
def n1011010111110T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111110W
theorem n1011010111110V : n1011010111110T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010111110B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011010111110B) n1011010111110W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,0,-183702000000,183702000000,-61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011010111110B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[27556832070610138000,1808238893721892812580,-9358109481986142000000,15629037768518187000000,-24706314086650341000000,63028542650498913000000,-71263980679382360000000,37480390274599865000000,-8235438028883447000000,0,0,0,0,0,0,961167966152516200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111110W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111110W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1011010111111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3296,3328),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111111W : Witness := #[(0,168040877228),(4,218988598456),(5,196990962930),(7,196990962930),(9,218988598456)]
def n1011010111111T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111111W
theorem n1011010111111V : n1011010111111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010111111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 2 n1011010111111B) n1011010111111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14083820000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20819560000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26636790000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-153085000000,122468000000,-122468000000,91851000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 2 n1011010111111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[8319483609232792000,3201013637961882800000,-18767318542982972000000,33523869594636760000000,-21461324970581140000000,20787823363681598000000,-26819095675709408000000,20114321756782056000000,-6704773918927352000000,0,0,0,0,0,0,3486482437842223040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111111W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1011010111111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n1011010111110T n1011010111111T
theorem n101101011111V : n101101011111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101011111B := by
  change _ ∧ n1011010111110T.valid _ _ (n101101011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111111T.valid _ _ (n101101011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010111110B := by funext i; fin_cases i <;> rfl
  have R : n101101011111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011010111111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010111110V,n1011010111111V⟩

def n10110101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011110T n101101011111T
theorem n10110101111V : n10110101111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110101111B := by
  change _ ∧ n101101011110T.valid _ _ (n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011111T.valid _ _ (n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011110B := by funext i; fin_cases i <;> rfl
  have R : n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011110V,n101101011111V⟩

def n1011010111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101110T n10110101111T
theorem n1011010111V : n1011010111T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010111B := by
  change _ ∧ n10110101110T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101111T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101110B := by funext i; fin_cases i <;> rfl
  have R : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101110V,n10110101111V⟩

def n101101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011010110T n1011010111T
theorem n101101011V : n101101011T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n101101011B := by
  change _ ∧ n1011010110T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011010110B := by funext i; fin_cases i <;> rfl
  have R : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010110V,n1011010111V⟩

def n10110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101010T n101101011T
theorem n10110101V : n10110101T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n10110101B := by
  change _ ∧ n101101010T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101010B := by funext i; fin_cases i <;> rfl
  have R : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101010V,n101101011V⟩

def n1011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1536,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n10110100T n10110101T
theorem n1011010V : n1011010T.valid (certificateCheck System.j5 2 atomColumns) (orderRequired System.j5) n1011010B := by
  change _ ∧ n10110100T.valid _ _ (n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101T.valid _ _ (n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n10110100B := by funext i; fin_cases i <;> rfl
  have R : n1011010B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n10110101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110100V,n10110101V⟩

end HTTrees.Section8.CertJ5R3
