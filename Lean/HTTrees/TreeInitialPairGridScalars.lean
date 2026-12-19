module

public import HTTrees.TreeInitialPairSlope

@[expose] public section

namespace HTTrees.Exterior

abbrev PairPoint := ℚ×ℚ×ℚ

def pairC (z : PairPoint) : ℚ := z.2.1
def pairB (z : PairPoint) : ℚ := z.1
def pairJ (z : PairPoint) : ℚ := z.2.2
def pairA (z : PairPoint) : ℚ := 1/2-(61234/100000)*pairC z
def pairL0 (z : PairPoint) : ℚ := (76/100)*pairJ z-(147/1000)*(1-pairB z-pairC z)
def pairLu (z : PairPoint) : ℚ := (388/1000)*pairJ z
def pairDelta (z : PairPoint) : ℚ := (253/1000)*(pairJ z+pairB z-pairC z)-(612/1000)*pairL0 z
def pairD0 (z : PairPoint) : ℚ := 853/1000-(124/100)*pairA z-pairJ z+(1612/1000)*pairL0 z
def pairEps : ℚ := 2/1000000

def pairD (d : Bool) (u : ℚ) (z : PairPoint) : ℚ :=
  (if d then pairJ z*(1+u+388/1000+(388/1000)^2*(1-u))
    else pairA z+(pairJ z-pairL0 z)*u+pairDelta z)+pairEps

def pairF (t : Bool) (u v : ℚ) (z : PairPoint) : ℚ :=
  if t then 1-362/1000-pairJ z+2*pairLu z+41/100-pairD0 z*v
  else 1+(253/1000)*(pairJ z+pairB z-pairC z)-(612/1000)*pairL0 z*(1-u)-pairD0 z*v

def pairFlast (t : Bool) (u v : ℚ) (z : PairPoint) : ℚ :=
  if t then 41/100+pairLu z+((24/100)*pairA z+147/1000-(612/1000)*pairL0 z)*(1-v)
  else (124/100)*pairA z+147/1000+pairJ z-pairL0 z+pairDelta z+
    (pairJ z-(1612/1000)*pairL0 z)*u-
    ((24/100)*pairA z+147/1000-(24/100)*pairLu z-(147/1000)*pairJ z)*v

def pairVertex (i : Fin 4) : PairPoint :=
  let e : ℚ := (388/1000)*(82/100)/(1388/1000)
  let f : ℚ := (388/1000)/(1776/1000)
  ![(18/100,18/100,18/100),
    (18/100,18/100,(388/1000)*(64/100)),
    (e,18/100,e),(f,f,f)] i

def pairBary (z : PairPoint) (i : Fin 4) : ℚ :=
  ![((388/1000)*(1-pairB z-pairC z)-pairJ z)/((388/1000)*(64/100)-18/100),
    (pairJ z-pairB z)/((388/1000)*(64/100)-18/100),
    (pairB z-pairC z)/((388/1000)*(82/100)/(1388/1000)-18/100),
    (pairC z-18/100)/((388/1000)/(1776/1000)-18/100)] i

theorem pair_bary_nonneg (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z)) (i : Fin 4) : 0≤pairBary z i := by
  fin_cases i <;> simp [pairBary] <;> apply div_nonneg <;> first | linarith | norm_num

theorem pair_bary_affine (z : PairPoint) (a b c d : ℚ) :
    (∑ i : Fin 4, pairBary z i *
      (a+b*pairB (pairVertex i)+c*pairC (pairVertex i)+d*pairJ (pairVertex i)))=
      a+b*pairB z+c*pairC z+d*pairJ z := by
  rcases z with ⟨B,C,J⟩
  norm_num [Fin.sum_univ_succ,pairBary,pairVertex,pairB,pairC,pairJ]
  ring

theorem pair_bary_sum (z : PairPoint) : (∑ i : Fin 4, pairBary z i)=1 := by
  simpa only [zero_mul,add_zero,mul_one] using pair_bary_affine z 1 0 0 0


def pairGridProb (a j k : ℕ) : ℚ :=
  38766/100000+max 0 (-(20/1000)+(205/1000)*(a:ℚ)+(23/100)*(k:ℚ)-(31/100)*(j:ℚ))/(60+a:ℕ)

def pairGridCdf (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, z => if z=0 then 0 else 1
  | n+1, j, k, z =>
    let p := pairGridProb a j k
    if z≤2^n then p*pairGridCdf a n (j+1) k z
    else p+(1-p)*pairGridCdf a n j (k+1) (z-2^n)

def pairGridU (last : Bool) (z : ℕ) : ℚ :=
  if last then pairGridCdf 0 8 0 2 z else pairGridCdf 0 8 1 1 z

def pairGridV (last : Bool) (z : ℕ) : ℚ :=
  1-(if last then pairGridCdf 2 8 2 0 (min 256 (257-z))
    else pairGridCdf 2 8 1 1 (min 256 (257-z)))

def pairGridTarget (t d : Bool) : ℚ :=
  if t then if d then 465/1000 else 470/1000 else 486/1000

def pairGridY (n : ℕ) (t : Bool) (z : PairPoint) : ℚ :=
  if n≤2 then 1 else pairF t (pairGridU false n) (pairGridV false n) z+pairC z+pairEps-1

def pairGridDual (n : ℕ) (t d : Bool) : ℚ :=
  let vals := ([0,1,2,3] : List (Fin 4)).map pairVertex
  let lower := vals.foldl (fun u z =>
    let y := pairGridY n t z
    if y < 0 then max u ((pairD d (pairGridU false n) z-pairGridTarget t d)/(-y)) else u) 0
  let upper := vals.foldl (fun u z =>
    let y := pairGridY n t z
    if 0 < y then min u ((pairGridTarget t d-pairD d (pairGridU false n) z)/y) else u) (lower+1)
  (lower+upper)/2

def pairGridCheck (n : ℕ) : Bool :=
  ([false,true] : List Bool).all fun t =>
    ([false,true] : List Bool).all fun d =>
      decide (0≤pairGridDual n t d) &&
        ([0,1,2,3] : List (Fin 4)).all fun i =>
          let z := pairVertex i
          decide (pairD d (pairGridU false n) z+pairGridDual n t d*pairGridY n t z < pairGridTarget t d)

def pairGridLastCheck (n : ℕ) : Bool :=
  ([0,1,2,3] : List (Fin 4)).all fun i =>
    let z := pairVertex i
    decide (pairFlast false (pairGridU true n) (pairGridV true n) z+pairC z < 975/1000) &&
    decide (pairFlast true (pairGridU true n) (pairGridV true n) z+pairC z < 905/1000)


end HTTrees.Exterior
