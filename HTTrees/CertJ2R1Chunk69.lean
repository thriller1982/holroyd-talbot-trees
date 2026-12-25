module

public import HTTrees.Section8RowsFnMemo
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ2R1

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n11110100000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2176,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100000001W : Witness := #[(0,263324886614),(4,245558371129),(11,245558371129),(14,219413728157),(15,26144642971)]
def n11110100000001T : GridCover (Fin System.j2.ncut) Witness := .leaf n11110100000001W
theorem n11110100000001V : n11110100000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100000001B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11110100000001B) n11110100000001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[918102730881059714048,-4609792294436814000000,7518260648825976000000,0,0,0,0,0,0,0,0,0,0,0,0,3493250859791091880000],#[1718573264724166714048,-4609792294436814000000,-15036521297774420000000,67664345839739954000000,-75182606488565930000000,37591303244282965000000,-7518260648856593000000,0,0,0,0,0,0,0,0,3493250859791091880000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11110100000001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11110100000001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111010000001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3200,3328),(2048,2304),(3072,3328)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000001W : Witness := #[(0,227413586882),(4,257528804373),(11,257528804373),(14,213884186619),(15,43644617754)]
def n1111010000001T : GridCover (Fin System.j2.ncut) Witness := .leaf n1111010000001W
theorem n1111010000001V : n1111010000001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000001B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1111010000001B) n1111010000001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,0,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[331430451043177621718,3731487541383806000000,-23654278210464423000000,47308556420928846000000,-31539037613952564000000,7884759403488141000000,0,0,0,0,0,0,0,0,0,3405215913691239960000],#[1667697712817395621718,-4153271862104335000000,-15769518806976282000000,70962834631393269000000,-78847594034881410000000,39423797017440705000000,-7884759403488141000000,0,0,0,0,0,0,0,0,3405215913691239960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1111010000001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1111010000001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111010000010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3200),(2048,2304),(3328,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000010T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1111010000010V : n1111010000010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000010B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1111010000011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3200,3328),(2048,2304),(3328,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010000011W : Witness := #[(0,227413586882),(4,257528804373),(11,257528804373),(14,213884186619),(15,43644617754)]
def n1111010000011T : GridCover (Fin System.j2.ncut) Witness := .leaf n1111010000011W
theorem n1111010000011V : n1111010000011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010000011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1111010000011B) n1111010000011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0,30616938766,0,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[331430451043177621718,3731487541383806000000,-23654278210464423000000,47308556420928846000000,-31539037613952564000000,7884759403488141000000,0,0,0,0,0,0,0,0,0,3405215913691239960000],#[1667697712817395621718,-4153271862104335000000,-15769518806976282000000,70962834631393269000000,-78847594034881410000000,39423797017440705000000,-7884759403488141000000,0,0,0,0,0,0,0,0,3405215913691239960000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1111010000011W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1111010000011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11110100001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2304,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11110100001W : Witness := #[(0,266462285932),(4,244512571356),(11,244512571356),(14,224126433854),(15,20386137502)]
def n11110100001T : GridCover (Fin System.j2.ncut) Witness := .leaf n11110100001W
theorem n11110100001V : n11110100001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n11110100001B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n11110100001B) n11110100001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-91851000000,183702000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,19383000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,19383000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,30616938766,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[993115248309839154696,-4438195512886696000000,7486241397206652000000,0,0,0,0,0,0,0,0,0,0,0,0,3568281093160117360000],#[1617277620208573154696,-4438195512886696000000,-7486241397206652000000,37431206986033260000000,-29944965588826608000000,7486241397206652000000,0,0,0,0,0,0,0,0,0,3568281093160117360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n11110100001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n11110100001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111010001B : GridBox (Fin System.j2.ncut) := fun i => (#[(3328,3584),(2048,2560),(3072,3584)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010001W : Witness := #[(0,241261223884),(4,252912925372),(11,252912925372),(14,207475851829),(15,45437073543)]
def n1111010001T : GridCover (Fin System.j2.ncut) Witness := .leaf n1111010001W
theorem n1111010001V : n1111010001T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010001B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1111010001B) n1111010001W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[509682858103802386952,2987097699793572000000,-15486870072229048000000,23230305108343572000000,-7743435036114524000000,0,0,0,0,0,0,0,0,0,0,3303189840833216360000],#[1900829738769833386952,-4756337336320952000000,-7743435036114524000000,38717175180572620000000,-30973740144458096000000,7743435036114524000000,0,0,0,0,0,0,0,0,0,3303189840833216360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1111010001W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1111010001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1111010010B : GridBox (Fin System.j2.ncut) := fun i => (#[(3072,3328),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010010T : GridCover (Fin System.j2.ncut) Witness := .orderSkip ⟨0,by decide⟩ ⟨2,by decide⟩
theorem n1111010010V : n1111010010T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010010B := by
  exact ⟨⟨rfl,rfl,rfl⟩,by decide⟩

def n1111010011B : GridBox (Fin System.j2.ncut) := fun i => (#[(3328,3584),(2048,2560),(3584,4096)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1111010011W : Witness := #[(0,241261223884),(4,252912925372),(11,252912925372),(14,207475851829),(15,45437073543)]
def n1111010011T : GridCover (Fin System.j2.ncut) Witness := .leaf n1111010011W
theorem n1111010011V : n1111010011T.valid (certificateCheck System.j2 0 atomColumns) (orderRequired System.j2) n1111010011B := by
  change LeafVerified System.j2 atomColumns (gridRows System.j2 0 n1111010011B) n1111010011W
  rw [← gridRowsFnMemo_eq]
  let Raw : Array (Array Int) := #[#[0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[30617000000,30617000000,30617000000,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-13165310000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[],#[],#[],#[],#[0,0,0,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[],#[],#[-30617000000,-30617000000,-30617000000,-30617000000,5616938766,50000000000,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,15920840000,5616938766,50000000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,15920840000],#[-30617000000,-30617000000,-30617000000,-30617000000,-61234,0,-61234000000,91851000000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,30616938766,0,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0,0,0]]
  let Mat : Array (Row System.j2) := Raw.map (fun q => ⟨q⟩)
  apply leafVerified_congr_selected _ _ Mat _ _
  · decide +kernel
  · intro i
    fin_cases i <;> apply beq_iff_eq.mp <;> decide +kernel
  let V : Fin System.j2.groups → Fin 16 → Int := fun g h => (((#[#[509682858103802386952,2987097699793572000000,-15486870072229048000000,23230305108343572000000,-7743435036114524000000,0,0,0,0,0,0,0,0,0,0,3303189840833216360000],#[1900829738769833386952,-4756337336320952000000,-7743435036114524000000,38717175180572620000000,-30973740144458096000000,7743435036114524000000,0,0,0,0,0,0,0,0,0,3303189840833216360000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j2 _ n1111010011W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j2 Mat n1111010011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

end HTTrees.Section8.CertJ2R1
