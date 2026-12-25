module

public import HTTrees.Section8Coverage
public import HTTrees.Section8ReplaySparse

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

def prefixMemoCheck (pair : ℕ × Array Int) : Bool :=
  pair.2 == prefixVector 12 pair.1

def prefixMemoApply (L : List (ℕ × Array Int)) (k : ℕ) : Array Int :=
  (L.lookup k).getD (prefixVector 12 k)

theorem prefixMemoApply_eq {L : List (ℕ × Array Int)}
    (h : L.all prefixMemoCheck=true) (k : ℕ) :
    prefixMemoApply L k=prefixVector 12 k := by
  unfold prefixMemoApply
  cases hL : L.lookup k with
  | none => rfl
  | some a =>
    obtain ⟨l,r,he,_⟩ := List.lookup_eq_some_iff.mp hL
    have H : (k,a) ∈ L := by rw [he]; simp
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ H)

set_option maxHeartbeats 0
set_option maxRecDepth 8192
def prefixMemoPart0 : List (ℕ × Array Int) := [(64,#[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]),(128,#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]),(192,#[0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0]),(256,#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]),(384,#[0,0,0,0,2,-1,0,0,0,0,0,0,0,0,0]),(512,#[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]),(768,#[0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0]),(896,#[0,0,0,3,-3,1,0,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart0_ok : prefixMemoPart0.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart1 : List (ℕ × Array Int) := [(960,#[0,0,0,4,-6,4,-1,0,0,0,0,0,0,0,0]),(992,#[0,0,0,5,-10,10,-5,1,0,0,0,0,0,0,0]),(1008,#[0,0,0,6,-15,20,-15,6,-1,0,0,0,0,0,0]),(1016,#[0,0,0,7,-21,35,-35,21,-7,1,0,0,0,0,0]),(1024,#[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]),(1028,#[0,0,1,0,0,0,0,0,0,1,-1,0,0,0,0]),(1032,#[0,0,1,0,0,0,0,0,1,-1,0,0,0,0,0]),(1040,#[0,0,1,0,0,0,0,1,-1,0,0,0,0,0,0])]
private theorem prefixMemoPart1_ok : prefixMemoPart1.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart2 : List (ℕ × Array Int) := [(1056,#[0,0,1,0,0,0,1,-1,0,0,0,0,0,0,0]),(1088,#[0,0,1,0,0,1,-1,0,0,0,0,0,0,0,0]),(1152,#[0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0]),(1216,#[0,0,1,0,2,-3,1,0,0,0,0,0,0,0,0]),(1248,#[0,0,1,0,3,-6,4,-1,0,0,0,0,0,0,0]),(1280,#[0,0,1,1,-1,0,0,0,0,0,0,0,0,0,0]),(1312,#[0,0,1,1,-1,1,-2,1,0,0,0,0,0,0,0]),(1344,#[0,0,1,1,0,-2,1,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart2_ok : prefixMemoPart2.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart3 : List (ℕ × Array Int) := [(1376,#[0,0,1,1,1,-5,4,-1,0,0,0,0,0,0,0]),(1392,#[0,0,1,1,2,-9,10,-5,1,0,0,0,0,0,0]),(1408,#[0,0,1,2,-3,1,0,0,0,0,0,0,0,0,0]),(1440,#[0,0,1,2,-2,-2,3,-1,0,0,0,0,0,0,0]),(1472,#[0,0,1,3,-6,4,-1,0,0,0,0,0,0,0,0]),(1536,#[0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0]),(1600,#[0,0,2,-1,1,-2,1,0,0,0,0,0,0,0,0]),(1664,#[0,0,2,0,-2,1,0,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart3_ok : prefixMemoPart3.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart4 : List (ℕ × Array Int) := [(1728,#[0,0,2,1,-5,4,-1,0,0,0,0,0,0,0,0]),(1792,#[0,0,3,-3,1,0,0,0,0,0,0,0,0,0,0]),(1856,#[0,0,3,-2,-2,3,-1,0,0,0,0,0,0,0,0]),(1888,#[0,0,3,-1,-6,9,-5,1,0,0,0,0,0,0,0]),(1920,#[0,0,4,-6,4,-1,0,0,0,0,0,0,0,0,0]),(1952,#[0,0,4,-5,0,5,-4,1,0,0,0,0,0,0,0]),(1984,#[0,0,5,-10,10,-5,1,0,0,0,0,0,0,0,0]),(2016,#[0,0,6,-15,20,-15,6,-1,0,0,0,0,0,0,0])]
private theorem prefixMemoPart4_ok : prefixMemoPart4.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart5 : List (ℕ × Array Int) := [(2032,#[0,0,7,-21,35,-35,21,-7,1,0,0,0,0,0,0]),(2040,#[0,0,8,-28,56,-70,56,-28,8,-1,0,0,0,0,0]),(2044,#[0,0,9,-36,84,-126,126,-84,36,-9,1,0,0,0,0]),(2048,#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]),(2052,#[0,1,0,0,0,0,0,0,0,1,-1,0,0,0,0]),(2056,#[0,1,0,0,0,0,0,0,1,-1,0,0,0,0,0]),(2064,#[0,1,0,0,0,0,0,1,-1,0,0,0,0,0,0]),(2080,#[0,1,0,0,0,0,1,-1,0,0,0,0,0,0,0])]
private theorem prefixMemoPart5_ok : prefixMemoPart5.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart6 : List (ℕ × Array Int) := [(2112,#[0,1,0,0,0,1,-1,0,0,0,0,0,0,0,0]),(2144,#[0,1,0,0,0,2,-3,1,0,0,0,0,0,0,0]),(2176,#[0,1,0,0,1,-1,0,0,0,0,0,0,0,0,0]),(2208,#[0,1,0,0,1,0,-2,1,0,0,0,0,0,0,0]),(2240,#[0,1,0,0,2,-3,1,0,0,0,0,0,0,0,0]),(2304,#[0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0]),(2368,#[0,1,0,1,0,-2,1,0,0,0,0,0,0,0,0]),(2432,#[0,1,0,2,-3,1,0,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart6_ok : prefixMemoPart6.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart7 : List (ℕ × Array Int) := [(2496,#[0,1,0,3,-6,4,-1,0,0,0,0,0,0,0,0]),(2560,#[0,1,1,-1,0,0,0,0,0,0,0,0,0,0,0]),(2624,#[0,1,1,-1,1,-2,1,0,0,0,0,0,0,0,0]),(2656,#[0,1,1,-1,2,-5,4,-1,0,0,0,0,0,0,0]),(2688,#[0,1,1,0,-2,1,0,0,0,0,0,0,0,0,0]),(2704,#[0,1,1,0,-2,2,-3,3,-1,0,0,0,0,0,0]),(2720,#[0,1,1,0,-1,-2,3,-1,0,0,0,0,0,0,0]),(2752,#[0,1,1,1,-5,4,-1,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart7_ok : prefixMemoPart7.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart8 : List (ℕ × Array Int) := [(2784,#[0,1,1,2,-9,10,-5,1,0,0,0,0,0,0,0]),(2816,#[0,1,2,-3,1,0,0,0,0,0,0,0,0,0,0]),(2848,#[0,1,2,-3,2,-3,3,-1,0,0,0,0,0,0,0]),(2880,#[0,1,2,-2,-2,3,-1,0,0,0,0,0,0,0,0]),(2944,#[0,1,3,-6,4,-1,0,0,0,0,0,0,0,0,0]),(3008,#[0,1,4,-10,10,-5,1,0,0,0,0,0,0,0,0]),(3040,#[0,1,5,-15,20,-15,6,-1,0,0,0,0,0,0,0]),(3056,#[0,1,6,-21,35,-35,21,-7,1,0,0,0,0,0,0])]
private theorem prefixMemoPart8_ok : prefixMemoPart8.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart9 : List (ℕ × Array Int) := [(3064,#[0,1,7,-28,56,-70,56,-28,8,-1,0,0,0,0,0]),(3068,#[0,1,8,-36,84,-126,126,-84,36,-9,1,0,0,0,0]),(3072,#[0,2,-1,0,0,0,0,0,0,0,0,0,0,0,0]),(3080,#[0,2,-1,0,0,0,0,1,-2,1,0,0,0,0,0]),(3088,#[0,2,-1,0,0,0,1,-2,1,0,0,0,0,0,0]),(3104,#[0,2,-1,0,0,1,-2,1,0,0,0,0,0,0,0]),(3136,#[0,2,-1,0,1,-2,1,0,0,0,0,0,0,0,0]),(3200,#[0,2,-1,1,-2,1,0,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart9_ok : prefixMemoPart9.all prefixMemoCheck=true := by decide +kernel
def prefixMemoPart10 : List (ℕ × Array Int) := [(3328,#[0,2,0,-2,1,0,0,0,0,0,0,0,0,0,0]),(3584,#[0,3,-3,1,0,0,0,0,0,0,0,0,0,0,0]),(3712,#[0,3,-2,-2,3,-1,0,0,0,0,0,0,0,0,0]),(3840,#[0,4,-6,4,-1,0,0,0,0,0,0,0,0,0,0]),(3904,#[0,4,-5,0,5,-4,1,0,0,0,0,0,0,0,0]),(3968,#[0,5,-10,10,-5,1,0,0,0,0,0,0,0,0,0]),(4032,#[0,6,-15,20,-15,6,-1,0,0,0,0,0,0,0,0]),(4096,#[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
private theorem prefixMemoPart10_ok : prefixMemoPart10.all prefixMemoCheck=true := by decide +kernel
def prefixMemoData := prefixMemoPart0 ++ prefixMemoPart1 ++ prefixMemoPart2 ++ prefixMemoPart3 ++ prefixMemoPart4 ++ prefixMemoPart5 ++ prefixMemoPart6 ++ prefixMemoPart7 ++ prefixMemoPart8 ++ prefixMemoPart9 ++ prefixMemoPart10
theorem prefixMemoData_ok : prefixMemoData.all prefixMemoCheck=true := by
  simp only [prefixMemoData,List.all_append,prefixMemoPart0_ok,prefixMemoPart1_ok,prefixMemoPart2_ok,prefixMemoPart3_ok,prefixMemoPart4_ok,prefixMemoPart5_ok,prefixMemoPart6_ok,prefixMemoPart7_ok,prefixMemoPart8_ok,prefixMemoPart9_ok,prefixMemoPart10_ok,Bool.and_self]

def prefixMemo12 (k : ℕ) := prefixMemoApply prefixMemoData k

theorem prefixMemo12_eq (k : ℕ) : prefixMemo12 k=prefixVector 12 k :=
  prefixMemoApply_eq prefixMemoData_ok k
def bracketMemo (s : System) (f : Weight) (k : Nat) : Row s :=
  let p := prefixMemo12 k
  rowOf s fun i =>
    if i < s.nvar then 0 else
      let g : Int := (i-s.nvar)/16
      let j : Int := (i-s.nvar)%16
      if j = 15 then 0 else
        let oneTerm := fun power : Int => if j-power < 0 then 0 else
          f g power * p[(j-power).toNat]?.getD 0
        scale * (oneTerm (-1) + oneTerm 0 + oneTerm 1 + oneTerm 2 +
          if j = 0 && k = 4096 then 5 * f g (-1) else 0)

def rowsJ2Memo (box : CutBox) : Array (Row .j2) :=
  let c := (box[0]?.getD (0,0)).2
  let cl := (box[0]?.getD (0,0)).1
  let s := (box[1]?.getD (0,0)).2
  let sl := (box[1]?.getD (0,0)).1
  let h := min c (box[2]?.getD (0,0)).2
  let hl := (box[2]?.getD (0,0)).1
  let y := ordinary .j2 0
  let u := ordinary .j2 1
  let w := ordinary .j2 2
  let z := ordinary .j2 3
  let D := y + u + w + z
  let B0 := relaxedThreshold .j2
  let Y := capY .j2
  let eps := epsilon .j2
  let f0 := weight fun j => (0,0,j,0)
  let f1 := weight fun j => (0,j,-j,0)
  let f2 := weight fun j => (0,1-j,0,0)
  let f3 := weight fun j => (1,-1-j,j,0)
  let cap := bracketMemo .j2 f3 (4096-cl)
  let K := constant6 .j2 489000
  commonRows .j2 ++ #[
    y+u+w-constant6 .j2 430000, K-D, y+z-constant6 .j2 410000,
    K-y-bracketMemo .j2 f1 c-bracketMemo .j2 f2 c-eps, y-bracketMemo .j2 f0 c,
    u-bracketMemo .j2 f1 s, w-bracketMemo .j2 f2 s, z-bracketMemo .j2 f1 (4096-sl),
    u+z-bracketMemo .j2 f1 h-bracketMemo .j2 f1 (4096-hl)-eps,
    K-y-w-bracketMemo .j2 f1 h-eps, B0-D-cap-eps, Y-D-cap-eps]

def rowsJ7Memo (idx : Nat) (box : CutBox) : Array (Row .j7) :=
  let (l,h,g0,g1) := j4[idx]?.getD (0,0,0,0)
  let (c0,u0) := box[0]?.getD (0,0)
  let (c1,u1) := box[1]?.getD (0,0)
  let (c2,u2) := box[2]?.getD (0,0)
  let (c3,u3) := box[3]?.getD (0,0)
  let x := ordinary .j7 0
  let y := ordinary .j7 1
  let z := ordinary .j7 2
  let w := ordinary .j7 3
  let D := x+y+z+w
  let e := epsilon .j7
  let B0 := relaxedThreshold .j7
  let Y := capY .j7
  let f0 := weight fun j => (0,0,0,j)
  let f1 := weight fun j => (0,0,j,-j)
  let f2 := weight fun j => (0,0,1,-j)
  let f3 := weight fun j => (0,1,-1-j,j)
  let b1 := bracketMemo .j7 (crossWeight f3) (4096-c0)
  let b2 := bracketMemo .j7 (crossWeight f2) (4096-c1)
  let b3 := bracketMemo .j7 (crossWeight f1) (4096-c2)
  let b4 := bracketMemo .j7 (crossWeight f0) (4096-c3)
  let cap := D+e+b1+b2
  commonRows .j7 ++ #[constant6 .j7 (1000*l)-D, D-constant6 .j7 (1000*h),
    x+z-first6 .j7 (1000*g0), first6 .j7 (1000*g1)-x-y-z,
    x-bracketMemo .j7 f0 u0-e, y-bracketMemo .j7 f1 u1, z-bracketMemo .j7 f2 u2, w-bracketMemo .j7 f3 u3,
    first6 .j7 (1000*g1)-bracketMemo .j7 wtT u0-e, x+y-constant6 .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6 .j7 410000+x+y]

theorem bracketMemo_eq (s : System) (f : Weight) (k : ℕ) : bracketMemo s f k=bracket s f k := by
  simp only [bracketMemo,bracket,prefixMemo12_eq]

theorem rowsJ2Memo_eq (B : CutBox) : rowsJ2Memo B=rowsJ2 B := by
  simp only [rowsJ2Memo,rowsJ2,bracketMemo_eq]

theorem rowsJ7Memo_eq (i : ℕ) (B : CutBox) : rowsJ7Memo i B=rowsJ7 i B := by
  simp only [rowsJ7Memo,rowsJ7,bracketMemo_eq]

def gridRowsMemo : (s : System) → ℕ → GridBox (Fin s.ncut) → Array (Row s)
  | .j2, _, b => rowsJ2Memo (Array.ofFn b)
  | .j5, i, b => gridRows .j5 i b
  | .j7, i, b => rowsJ7Memo i (Array.ofFn b)

theorem gridRowsMemo_eq (s : System) (i : ℕ) (B : GridBox (Fin s.ncut)) :
    gridRowsMemo s i B=gridRows s i B := by
  cases s <;> simp only [gridRowsMemo,gridRows,buildRows,rowsJ2Memo_eq,rowsJ7Memo_eq]

#print axioms gridRowsMemo_eq
end HTTrees.Section8
