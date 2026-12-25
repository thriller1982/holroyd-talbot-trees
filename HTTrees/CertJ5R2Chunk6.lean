module

public import HTTrees.Section8PackedConstants
public import HTTrees.Section8Coverage

@[expose] public section

namespace HTTrees.Section8.CertJ5R2

open HTTrees.Separation
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def n101101010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3200),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101010W : Witness := #[(0,4002581030),(2,396491890434),(5,299752764268),(7,299752764268)]
def n101101010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101010W
theorem n101101010V : n101101010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101010B) n101101010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-30617000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,-11234000000,91851000000,-61234000000,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[44362022469174620000,1274553897791175920520,-6215668557768934000000,9177530383593356000000,-9177530383593356000000,18355060767186712000000,-9177530383593356000000,0,0,0,0,0,0,0,0,0]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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

def n101101011000B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011000W : Witness := #[(1,30665487555),(2,311728516258),(5,229925015529),(7,295843670572),(8,65918655043),(9,65918655043)]
def n101101011000T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011000W
theorem n101101011000V : n101101011000T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011000B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011000B) n101101011000W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,244936000000,-244936000000,122468000000,-30617000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011000B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[6296836156654507900,3198028502622832380240,-18662656648792317000000,35294854660772827000000,-34261543015418096000000,43270996848063089000000,-30176688263257103000000,7039614200451393000000,0,0,0,0,0,0,0,1368701338995084020000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011000W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011000W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011001B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1856,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011001W : Witness := #[(2,291769975809),(4,31847384777),(5,251449172818),(7,298661475818),(8,47212303000),(9,79059687777)]
def n101101011001T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011001W
theorem n101101011001V : n101101011001T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011001B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011001B) n101101011001W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-367404000000,306170000000,-153085000000,30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011001B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[5296145370574950000,3188981956467026138020,-19978252706036077000000,45384243360645387000000,-61790073147770320000000,77153792037037620000000,-50124825004771869000000,11564688865788115000000,0,0,0,0,0,0,0,1258696639547572680000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011001W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011001W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101100T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011000T n101101011001T
theorem n10110101100V : n10110101100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110101100B := by
  change _ ∧ n101101011000T.valid _ _ (n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011001T.valid _ _ (n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011000B := by funext i; fin_cases i <;> rfl
  have R : n10110101100B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011001B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011000V,n101101011001V⟩

def n101101011010B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1792,1856)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011010W : Witness := #[(4,111365753412),(7,259089497725),(8,259089497725),(9,370455251137)]
def n101101011010T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011010W
theorem n101101011010V : n101101011010T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011010B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011010B) n101101011010W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-91851000000,153085000000,0,-153085000000,122468000000,-30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,91851000000,61234000000,-183702000000,122468000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011010B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[546488773139687200000,7180534132788471000000,-51004944183293154000000,73689401031416212000000,38549543151815708000000,-115648629455447124000000,77099086303631416000000,-19274771575907854000000,0,0,0,0,0,0,0,5897958780511995080000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011010W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n101101011011W : Witness := #[(4,113854470429),(7,257430353047),(8,257430353047),(9,371284823476)]
def n101101011011T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011011W
theorem n101101011011V : n101101011011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011011B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011011B) n101101011011W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-122468000000,306170000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-61234000000,0,0,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011011B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[516859808958580150000,7196613733435308000000,-58658098155804686000000,124287960953858758000000,-85789215834649376000000,31526980476959996000000,-7881745119239999000000,0,0,0,0,0,0,0,0,5911166268989639840000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011011W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
theorem n10110101101V : n10110101101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110101101B := by
  change _ ∧ n101101011010T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011011T.valid _ _ (n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011010B := by funext i; fin_cases i <;> rfl
  have R : n10110101101B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011010V,n101101011011V⟩

def n1011010110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,1920)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101100T n10110101101T
theorem n1011010110V : n1011010110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010110B := by
  change _ ∧ n10110101100T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101101T.valid _ _ (n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101100B := by funext i; fin_cases i <;> rfl
  have R : n1011010110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101100V,n10110101101V⟩

def n101101011100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011100W : Witness := #[(2,290577820853),(4,30620666358),(5,257244773003),(7,301808539812),(8,44563766808),(9,75184433166)]
def n101101011100T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011100W
theorem n101101011100V : n101101011100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011100B) n101101011100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-336787000000,214319000000,-61234000000,0,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[430137246123300000,3246017754511538269340,-21010210808081231000000,50423900901022842000000,-71090260786736370000000,82781945574232014000000,-49752184924346076000000,10604880911784540000000,0,0,0,0,0,0,0,1196999330926579440000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011100W 30617000000000000000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011100W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n101101011101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011101W : Witness := #[(0,39823790384),(2,302623561761),(4,53480648405),(5,275295675522),(7,275295675522),(9,53480648405)]
def n101101011101T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011101W
theorem n101101011101V : n101101011101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011101B) n101101011101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-61234000000,153085000000,-122468000000,30617000000,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-61234000000,275553000000,-306170000000,122468000000,30617000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[4944313041404686000,1830599452267513276580,-10866863828909381000000,23165480807400039000000,-33231625517072998000000,48693306536148910000000,-32077493777612411000000,6791310685241189000000,0,0,0,0,0,0,0,851456846352260200000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011101W 30616999999969383000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011101W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101110B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3264),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101110T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011100T n101101011101T
theorem n10110101110V : n10110101110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110101110B := by
  change _ ∧ n101101011100T.valid _ _ (n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011101T.valid _ _ (n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011100B := by funext i; fin_cases i <;> rfl
  have R : n10110101110B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011100V,n101101011101V⟩

def n1011010111100B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3296),(1920,1984)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111100W : Witness := #[(4,112343799439),(5,132195568100),(7,302502656407),(8,170307088307),(9,282650887747)]
def n1011010111100T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111100W
theorem n1011010111100V : n1011010111100T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010111100B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011010111100B) n1011010111100W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,30617000000,-91851000000,275553000000,-306170000000,153085000000,-30617000000,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,-30617000000,-91851000000,91851000000,-30617000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011010111100B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[39816488134160650000,8170164243364371500000,-53248830506053232000000,122091794592244000000000,-140724936177697636000000,135608129630899659000000,-97941224357854007000000,42868989048611115000000,-9261723831213119000000,0,0,0,0,0,0,4500039559677947480000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n1011010111100W 30617000000000000000000 61234000000 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
def n1011010111101W : Witness := #[(4,117355384994),(5,116491753214),(7,293926994409),(8,177435241195),(9,294790626189)]
def n1011010111101T : GridCover (Fin System.j5.ncut) Witness := .leaf n1011010111101W
theorem n1011010111101V : n1011010111101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010111101B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n1011010111101B) n1011010111101W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,0,-153085000000,459255000000,-612340000000,459255000000,-183702000000,30617000000,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,153085000000,-183702000000,214319000000,-214319000000,122468000000,-30617000000,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n1011010111101B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[38957527241028900000,8085734332843157270000,-54186604076005894000000,126616044705152790000000,-144805997629877272000000,135668091121389663000000,-95774440892204181000000,41534953187781767000000,-9025604602028613000000,0,0,0,0,0,0,4693314393054878760000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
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
theorem n101101011110V : n101101011110T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011110B := by
  change _ ∧ n1011010111100T.valid _ _ (n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111101T.valid _ _ (n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n1011010111100B := by funext i; fin_cases i <;> rfl
  have R : n101101011110B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n1011010111101B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010111100V,n1011010111101V⟩

def n101101011111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1984,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011111W : Witness := #[(0,164588849693),(4,222266587440),(5,195438987714),(7,195438987714),(9,222266587440)]
def n101101011111T : GridCover (Fin System.j5.ncut) Witness := .leaf n101101011111W
theorem n101101011111V : n101101011111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011111B := by
  change LeafVerified System.j5 atomColumns (gridRows System.j5 1 n101101011111B) n101101011111W
  let Raw : Array (Array Int) := #[#[0,0,11083354000,-30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0,10409780000],#[0,0,0,-11868986220,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,13471480000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,30617000000,-13777650000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,0,0,20360305000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,-26024450000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[30617000000,0,0,0,-61234000000,0,61234000000,-30617000000,0,0,0,0,0,0,0,0,0,0],#[0,30617000000,0,-30617000000,30617000000,0,0,0,0,0,0,0,0,0,0,0,0,0],#[-30617000000,-30617000000,5617000000,19383000000,-30617000000,122468000000,0,-183702000000,183702000000,-61234000000,0,0,0,0,0,0,0,15920840000]]
  let Mat : Array (Row System.j5) := Raw.map (fun q => ⟨q⟩)
  have M : gridRows System.j5 1 n101101011111B = Mat := by
    apply materialRows_eq _ Raw
    decide +kernel
  rw [M]
  let V : Fin System.j5.groups → Fin 16 → Int := fun g h => (((#[#[10356658808074322000,3248173852047231770000,-18772647081329556000000,27220544430601920000000,11967510973679076000000,-46814572132742418000000,40830816645902880000000,-13610272215300960000000,0,0,0,0,0,0,0,3538670775978249600000]] : Array (Array Int))[g.val]?.getD #[])[h.val]?.getD 0)
  refine leafVerified_of_bitPack System.j5 _ n101101011111W 30617000000030617000000 0 V ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide
  · decide +kernel
  · have H : ∀ g h, V g h=compressedMoments System.j5 Mat n101101011111W g h := by decide +kernel
    funext g h; exact H g h
  · decide +kernel
  · intro g b
    rw [← packSlackFast_eq,← packedMask_eq]
    fin_cases g <;> fin_cases b <;> decide +kernel

def n10110101111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3264,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n101101011110T n101101011111T
theorem n10110101111V : n10110101111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110101111B := by
  change _ ∧ n101101011110T.valid _ _ (n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011111T.valid _ _ (n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n101101011110B := by funext i; fin_cases i <;> rfl
  have R : n10110101111B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n101101011111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101011110V,n101101011111V⟩

def n1011010111B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1920,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n1011010111T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n10110101110T n10110101111T
theorem n1011010111V : n1011010111T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n1011010111B := by
  change _ ∧ n10110101110T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n10110101111T.valid _ _ (n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n10110101110B := by funext i; fin_cases i <;> rfl
  have R : n1011010111B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n10110101111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n10110101110V,n10110101111V⟩

def n101101011B : GridBox (Fin System.j5.ncut) := fun i => (#[(3200,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n101101011T : GridCover (Fin System.j5.ncut) Witness := .split (⟨1,by decide⟩ : Fin System.j5.ncut) n1011010110T n1011010111T
theorem n101101011V : n101101011T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n101101011B := by
  change _ ∧ n1011010110T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false) ∧ n1011010111T.valid _ _ (n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true)
  have L : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) false=n1011010110B := by funext i; fin_cases i <;> rfl
  have R : n101101011B.halve (⟨1,by decide⟩ : Fin System.j5.ncut) true=n1011010111B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n1011010110V,n1011010111V⟩

def n10110101B : GridBox (Fin System.j5.ncut) := fun i => (#[(3072,3328),(1792,2048)] : Array (Nat × Nat))[i.val]?.getD (0,0)
def n10110101T : GridCover (Fin System.j5.ncut) Witness := .split (⟨0,by decide⟩ : Fin System.j5.ncut) n101101010T n101101011T
theorem n10110101V : n10110101T.valid (certificateCheck System.j5 1 atomColumns) (orderRequired System.j5) n10110101B := by
  change _ ∧ n101101010T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false) ∧ n101101011T.valid _ _ (n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true)
  have L : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) false=n101101010B := by funext i; fin_cases i <;> rfl
  have R : n10110101B.halve (⟨0,by decide⟩ : Fin System.j5.ncut) true=n101101011B := by funext i; fin_cases i <;> rfl
  rw [L,R]
  exact ⟨by decide,n101101010V,n101101011V⟩

end HTTrees.Section8.CertJ5R2
