module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R6

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n111000101010000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3536),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010000W : Witness := #[(0,195640942007),(4,231786052968),(5,170393476029),(7,170393476029),(9,231786052968)]
def n111000101010000T : GridCover (Fin System.j5.ncut) Witness := .leaf n111000101010000W
theorem n111000101010000V : n111000101010000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n111000101010000B) n111000101010000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,244936000000,-153085000000,-153085000000,275553000000,-153085000000,30617000000,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-61234000000,91851000000,-91851000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n111000101010000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[65814238613294000,2258965023267947960000,-10433874111159786000000,3759313056282726000000,27542309277196632000000,-4794904526735697000000,-47374466029063233000000,54049027083940293000000,-26084685277899465000000,5216937055579893000000,0,0,0,0,0,3690228663535053120000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n111000101010000W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n111000101010000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010101000100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3544),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000100W : Witness := #[(0,195858167321),(4,231301846433),(5,170769069907),(7,170769069907),(9,231301846433)]
def n11100010101000100T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101000100W
theorem n11100010101000100V : n11100010101000100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101000100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010101000100B) n11100010101000100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-61234000000,214319000000,30617000000,-612340000000,887893000000,-612340000000,214319000000,-30617000000,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-61234000000,214319000000,-275553000000,153085000000,-30617000000,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010101000100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[7003012459085905000,2251208542150467680000,-10456873226685238000000,3706664037793084000000,29517287661159172000000,-8935100651135703000000,-54996351841178253000000,87888744096783502000000,-69159889105656575000000,29517287661159172000000,-5228436613342619000000,0,0,0,0,3682519688764363720000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101000100W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101000100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n11100010101000101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3544,3552),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000101W : Witness := #[(0,197419094904),(4,233750958406),(5,167539494142),(7,167539494142),(9,233750958406)]
def n11100010101000101T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101000101W
theorem n11100010101000101V : n11100010101000101T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101000101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010101000101B) n11100010101000101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,0,61234000000,-30617000000,-30617000000,61234000000,30617000000,-153085000000,122468000000,-30617000000,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010101000101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[1392585817560538000,2179695216452572080000,-10259113384291228000000,-1075163889403838000000,64657040596522094000000,-109747886936428782000000,91256856569217214000000,-23620587059357182000000,-30654208775436896000000,28627012374066008000000,-7156753093516502000000,0,0,0,0,3721511608628581040000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101000101W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101000101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010100010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2048,2064)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100010T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n11100010101000100T n11100010101000101T
theorem n1110001010100010V : n1110001010100010T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010100010B := by
  change _ ∧ n11100010101000100T.valid _ _ (n1110001010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101000101T.valid _ _ (n1110001010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n11100010101000100B := by funext i; fin_cases i <;> rfl
  have R : n1110001010100010B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n11100010101000101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101000100V,n11100010101000101V⟩

def n1110001010100011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2064,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100011W : Witness := #[(0,353405680805),(4,323297159597),(9,323297159597)]
def n1110001010100011T : GridCover (Fin System.j5.ncut) Witness := .leaf n1110001010100011W
theorem n1110001010100011V : n1110001010100011T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010100011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n1110001010100011B) n1110001010100011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-244936000000,918510000000,-1745169000000,2081956000000,-1500233000000,581723000000,-91851000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n1110001010100011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[892568124227689309000,5344636250643315000000,-79187113083050792000000,296951674061440470000000,-564208180716736893000000,673090461205931732000000,-485021067633686101000000,188069393572245631000000,-29695167406144047000000,0,0,0,0,0,0,5147162350398301480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1110001010100011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n1110001010100011W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n111000101010001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3536,3552),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n111000101010001T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1110001010100010T n1110001010100011T
theorem n111000101010001V : n111000101010001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n111000101010001B := by
  change _ ∧ n1110001010100010T.valid _ _ (n111000101010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1110001010100011T.valid _ _ (n111000101010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n111000101010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1110001010100010B := by funext i; fin_cases i <;> rfl
  have R : n111000101010001B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1110001010100011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1110001010100010V,n1110001010100011V⟩

def n11100010101000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(2048,2080)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101000T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n111000101010000T n111000101010001T
theorem n11100010101000V : n11100010101000T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101000B := by
  change _ ∧ n111000101010000T.valid _ _ (n11100010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n111000101010001T.valid _ _ (n11100010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n11100010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n111000101010000B := by funext i; fin_cases i <;> rfl
  have R : n11100010101000B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n111000101010001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n111000101010000V,n111000101010001V⟩

def n11100010101001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(2080,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n11100010101001W : Witness := #[(0,345553410783),(4,327223294609),(9,327223294609)]
def n11100010101001T : GridCover (Fin System.j5.ncut) Witness := .leaf n11100010101001W
theorem n11100010101001V : n11100010101001T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n11100010101001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 5 n11100010101001B) n11100010101001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,14696160000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-14971713000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,22044240000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-27861470000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,-91851000000,428638000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,50000000000,-214319000000,704191000000,-1132829000000,1163446000000,-734808000000,244936000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 5 n11100010101001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[768810769633763965000,5781355952506889000000,-70130169277306271000000,230427699054006319000000,-370688037608618861000000,380706633219662614000000,-240446294665050072000000,80148764888350024000000,-10018595611043753000000,0,0,0,0,0,0,5209669717742751560000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n11100010101001W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n11100010101001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n1110001010100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3520,3552),(2048,2112)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1110001010100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n11100010101000T n11100010101001T
theorem n1110001010100V : n1110001010100T.valid (certificateCheck System.j5 5 atomColumns) (orderRequired System.j5) n1110001010100B := by
  change _ ∧ n11100010101000T.valid _ _ (n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n11100010101001T.valid _ _ (n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n11100010101000B := by funext i; fin_cases i <;> rfl
  have R : n1110001010100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n11100010101001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n11100010101000V,n11100010101001V⟩

end HTTrees.Section8.CertJ5R6
