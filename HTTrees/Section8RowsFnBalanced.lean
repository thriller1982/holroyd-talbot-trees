module
public import HTTrees.Section8RowsFnMemo

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

inductive PrefixMemoTree where
  | empty
  | node (lo : PrefixMemoTree) (pair : ℕ × Array Int) (hi : PrefixMemoTree)

def PrefixMemoTree.flatten : PrefixMemoTree → List (ℕ × Array Int)
  | .empty => []
  | .node lo x hi => lo.flatten ++ x :: hi.flatten

def PrefixMemoTree.lookup (k : ℕ) : PrefixMemoTree → Option (Array Int)
  | .empty => none
  | .node lo x hi => if k=x.1 then some x.2 else if k<x.1 then lo.lookup k else hi.lookup k

theorem PrefixMemoTree.lookup_mem {T : PrefixMemoTree} {k : ℕ} {a : Array Int}
    (h : T.lookup k = some a) : (k,a) ∈ T.flatten := by
  induction T with
  | empty => simp [PrefixMemoTree.lookup] at h
  | node l x r hl hr =>
    rcases x with ⟨j,b⟩
    simp only [PrefixMemoTree.lookup,PrefixMemoTree.flatten] at *
    split at h
    · rename_i hkj
      subst k
      simp only [Option.some.injEq] at h
      subst a
      simp
    · split at h
      · exact List.mem_append.mpr (Or.inl (hl h))
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (hr h)))

set_option maxHeartbeats 0
set_option maxRecDepth 8192
def prefixBalancedData : PrefixMemoTree := (.node (.node (.node (.node (.node (.node (.node .empty (64,#[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]) .empty) (128,#[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]) .empty) (192,#[0,0,0,0,0,2,-1,0,0,0,0,0,0,0,0]) (.node (.node .empty (256,#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]) .empty) (384,#[0,0,0,0,2,-1,0,0,0,0,0,0,0,0,0]) .empty)) (512,#[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]) (.node (.node (.node .empty (768,#[0,0,0,2,-1,0,0,0,0,0,0,0,0,0,0]) .empty) (896,#[0,0,0,3,-3,1,0,0,0,0,0,0,0,0,0]) .empty) (960,#[0,0,0,4,-6,4,-1,0,0,0,0,0,0,0,0]) (.node (.node .empty (992,#[0,0,0,5,-10,10,-5,1,0,0,0,0,0,0,0]) .empty) (1008,#[0,0,0,6,-15,20,-15,6,-1,0,0,0,0,0,0]) .empty))) (1016,#[0,0,0,7,-21,35,-35,21,-7,1,0,0,0,0,0]) (.node (.node (.node (.node .empty (1024,#[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]) .empty) (1028,#[0,0,1,0,0,0,0,0,0,1,-1,0,0,0,0]) .empty) (1032,#[0,0,1,0,0,0,0,0,1,-1,0,0,0,0,0]) (.node (.node .empty (1040,#[0,0,1,0,0,0,0,1,-1,0,0,0,0,0,0]) .empty) (1056,#[0,0,1,0,0,0,1,-1,0,0,0,0,0,0,0]) .empty)) (1088,#[0,0,1,0,0,1,-1,0,0,0,0,0,0,0,0]) (.node (.node (.node .empty (1152,#[0,0,1,0,1,-1,0,0,0,0,0,0,0,0,0]) .empty) (1216,#[0,0,1,0,2,-3,1,0,0,0,0,0,0,0,0]) .empty) (1248,#[0,0,1,0,3,-6,4,-1,0,0,0,0,0,0,0]) (.node .empty (1280,#[0,0,1,1,-1,0,0,0,0,0,0,0,0,0,0]) .empty)))) (1312,#[0,0,1,1,-1,1,-2,1,0,0,0,0,0,0,0]) (.node (.node (.node (.node (.node .empty (1344,#[0,0,1,1,0,-2,1,0,0,0,0,0,0,0,0]) .empty) (1376,#[0,0,1,1,1,-5,4,-1,0,0,0,0,0,0,0]) .empty) (1392,#[0,0,1,1,2,-9,10,-5,1,0,0,0,0,0,0]) (.node (.node .empty (1408,#[0,0,1,2,-3,1,0,0,0,0,0,0,0,0,0]) .empty) (1440,#[0,0,1,2,-2,-2,3,-1,0,0,0,0,0,0,0]) .empty)) (1472,#[0,0,1,3,-6,4,-1,0,0,0,0,0,0,0,0]) (.node (.node (.node .empty (1536,#[0,0,2,-1,0,0,0,0,0,0,0,0,0,0,0]) .empty) (1600,#[0,0,2,-1,1,-2,1,0,0,0,0,0,0,0,0]) .empty) (1664,#[0,0,2,0,-2,1,0,0,0,0,0,0,0,0,0]) (.node .empty (1728,#[0,0,2,1,-5,4,-1,0,0,0,0,0,0,0,0]) .empty))) (1792,#[0,0,3,-3,1,0,0,0,0,0,0,0,0,0,0]) (.node (.node (.node (.node .empty (1856,#[0,0,3,-2,-2,3,-1,0,0,0,0,0,0,0,0]) .empty) (1888,#[0,0,3,-1,-6,9,-5,1,0,0,0,0,0,0,0]) .empty) (1920,#[0,0,4,-6,4,-1,0,0,0,0,0,0,0,0,0]) (.node (.node .empty (1952,#[0,0,4,-5,0,5,-4,1,0,0,0,0,0,0,0]) .empty) (1984,#[0,0,5,-10,10,-5,1,0,0,0,0,0,0,0,0]) .empty)) (2016,#[0,0,6,-15,20,-15,6,-1,0,0,0,0,0,0,0]) (.node (.node (.node .empty (2032,#[0,0,7,-21,35,-35,21,-7,1,0,0,0,0,0,0]) .empty) (2040,#[0,0,8,-28,56,-70,56,-28,8,-1,0,0,0,0,0]) .empty) (2044,#[0,0,9,-36,84,-126,126,-84,36,-9,1,0,0,0,0]) (.node .empty (2048,#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]) .empty))))) (2052,#[0,1,0,0,0,0,0,0,0,1,-1,0,0,0,0]) (.node (.node (.node (.node (.node (.node .empty (2056,#[0,1,0,0,0,0,0,0,1,-1,0,0,0,0,0]) .empty) (2064,#[0,1,0,0,0,0,0,1,-1,0,0,0,0,0,0]) .empty) (2080,#[0,1,0,0,0,0,1,-1,0,0,0,0,0,0,0]) (.node (.node .empty (2112,#[0,1,0,0,0,1,-1,0,0,0,0,0,0,0,0]) .empty) (2144,#[0,1,0,0,0,2,-3,1,0,0,0,0,0,0,0]) .empty)) (2176,#[0,1,0,0,1,-1,0,0,0,0,0,0,0,0,0]) (.node (.node (.node .empty (2208,#[0,1,0,0,1,0,-2,1,0,0,0,0,0,0,0]) .empty) (2240,#[0,1,0,0,2,-3,1,0,0,0,0,0,0,0,0]) .empty) (2304,#[0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0]) (.node .empty (2368,#[0,1,0,1,0,-2,1,0,0,0,0,0,0,0,0]) .empty))) (2432,#[0,1,0,2,-3,1,0,0,0,0,0,0,0,0,0]) (.node (.node (.node (.node .empty (2496,#[0,1,0,3,-6,4,-1,0,0,0,0,0,0,0,0]) .empty) (2560,#[0,1,1,-1,0,0,0,0,0,0,0,0,0,0,0]) .empty) (2624,#[0,1,1,-1,1,-2,1,0,0,0,0,0,0,0,0]) (.node (.node .empty (2656,#[0,1,1,-1,2,-5,4,-1,0,0,0,0,0,0,0]) .empty) (2688,#[0,1,1,0,-2,1,0,0,0,0,0,0,0,0,0]) .empty)) (2704,#[0,1,1,0,-2,2,-3,3,-1,0,0,0,0,0,0]) (.node (.node (.node .empty (2720,#[0,1,1,0,-1,-2,3,-1,0,0,0,0,0,0,0]) .empty) (2752,#[0,1,1,1,-5,4,-1,0,0,0,0,0,0,0,0]) .empty) (2784,#[0,1,1,2,-9,10,-5,1,0,0,0,0,0,0,0]) (.node .empty (2816,#[0,1,2,-3,1,0,0,0,0,0,0,0,0,0,0]) .empty)))) (2848,#[0,1,2,-3,2,-3,3,-1,0,0,0,0,0,0,0]) (.node (.node (.node (.node (.node .empty (2880,#[0,1,2,-2,-2,3,-1,0,0,0,0,0,0,0,0]) .empty) (2944,#[0,1,3,-6,4,-1,0,0,0,0,0,0,0,0,0]) .empty) (3008,#[0,1,4,-10,10,-5,1,0,0,0,0,0,0,0,0]) (.node (.node .empty (3040,#[0,1,5,-15,20,-15,6,-1,0,0,0,0,0,0,0]) .empty) (3056,#[0,1,6,-21,35,-35,21,-7,1,0,0,0,0,0,0]) .empty)) (3064,#[0,1,7,-28,56,-70,56,-28,8,-1,0,0,0,0,0]) (.node (.node (.node .empty (3068,#[0,1,8,-36,84,-126,126,-84,36,-9,1,0,0,0,0]) .empty) (3072,#[0,2,-1,0,0,0,0,0,0,0,0,0,0,0,0]) .empty) (3080,#[0,2,-1,0,0,0,0,1,-2,1,0,0,0,0,0]) (.node .empty (3088,#[0,2,-1,0,0,0,1,-2,1,0,0,0,0,0,0]) .empty))) (3104,#[0,2,-1,0,0,1,-2,1,0,0,0,0,0,0,0]) (.node (.node (.node (.node .empty (3136,#[0,2,-1,0,1,-2,1,0,0,0,0,0,0,0,0]) .empty) (3200,#[0,2,-1,1,-2,1,0,0,0,0,0,0,0,0,0]) .empty) (3328,#[0,2,0,-2,1,0,0,0,0,0,0,0,0,0,0]) (.node (.node .empty (3584,#[0,3,-3,1,0,0,0,0,0,0,0,0,0,0,0]) .empty) (3712,#[0,3,-2,-2,3,-1,0,0,0,0,0,0,0,0,0]) .empty)) (3840,#[0,4,-6,4,-1,0,0,0,0,0,0,0,0,0,0]) (.node (.node (.node .empty (3904,#[0,4,-5,0,5,-4,1,0,0,0,0,0,0,0,0]) .empty) (3968,#[0,5,-10,10,-5,1,0,0,0,0,0,0,0,0,0]) .empty) (4032,#[0,6,-15,20,-15,6,-1,0,0,0,0,0,0,0,0]) (.node .empty (4096,#[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) .empty))))))

theorem prefixBalanced_flatten : prefixBalancedData.flatten = prefixMemoData := by decide +kernel

def prefixBalanced12 (k : ℕ) : Array Int :=
  (prefixBalancedData.lookup k).getD (prefixVector 12 k)

theorem prefixBalanced12_eq (k : ℕ) : prefixBalanced12 k=prefixVector 12 k := by
  unfold prefixBalanced12
  cases h : prefixBalancedData.lookup k with
  | none => rfl
  | some p =>
    have H := PrefixMemoTree.lookup_mem h
    rw [prefixBalanced_flatten] at H
    exact beq_iff_eq.mp (List.all_eq_true.mp prefixMemoData_ok _ H)

def bracketFnBalanced (s : System) (f : Weight) (k : Nat) : ℕ→Int :=
  let p := prefixBalanced12 k
  fun i =>
    if i < s.nvar then 0 else
      let g : Int := (i-s.nvar)/16
      let j : Int := (i-s.nvar)%16
      if j = 15 then 0 else
        let oneTerm := fun power : Int => if j-power < 0 then 0 else
          f g power * p[(j-power).toNat]?.getD 0
        scale * (oneTerm (-1) + oneTerm 0 + oneTerm 1 + oneTerm 2 +
          if j = 0 && k = 4096 then 5 * f g (-1) else 0)

def rowsJ2FnBalanced (box : CutBox) : Array (ℕ→Int) :=
  let c := (box[0]?.getD (0,0)).2
  let cl := (box[0]?.getD (0,0)).1
  let s := (box[1]?.getD (0,0)).2
  let sl := (box[1]?.getD (0,0)).1
  let h := min c (box[2]?.getD (0,0)).2
  let hl := (box[2]?.getD (0,0)).1
  let y := ordinaryFn .j2 0
  let u := ordinaryFn .j2 1
  let w := ordinaryFn .j2 2
  let z := ordinaryFn .j2 3
  let D := y + u + w + z
  let B0 := relaxedThresholdFn .j2
  let Y := capYFn .j2
  let eps := epsilonFn .j2
  let f0 := weight fun j => (0,0,j,0)
  let f1 := weight fun j => (0,j,-j,0)
  let f2 := weight fun j => (0,1-j,0,0)
  let f3 := weight fun j => (1,-1-j,j,0)
  let cap := bracketFnBalanced .j2 f3 (4096-cl)
  let K := constant6Fn .j2 489000
  commonRowsFn .j2 ++ #[
    y+u+w-constant6Fn .j2 430000, K-D, y+z-constant6Fn .j2 410000,
    K-y-bracketFnBalanced .j2 f1 c-bracketFnBalanced .j2 f2 c-eps, y-bracketFnBalanced .j2 f0 c,
    u-bracketFnBalanced .j2 f1 s, w-bracketFnBalanced .j2 f2 s, z-bracketFnBalanced .j2 f1 (4096-sl),
    u+z-bracketFnBalanced .j2 f1 h-bracketFnBalanced .j2 f1 (4096-hl)-eps,
    K-y-w-bracketFnBalanced .j2 f1 h-eps, B0-D-cap-eps, Y-D-cap-eps]

def rowsJ7FnBalanced (idx : Nat) (box : CutBox) : Array (ℕ→Int) :=
  let (l,h,g0,g1) := j4[idx]?.getD (0,0,0,0)
  let (c0,u0) := box[0]?.getD (0,0)
  let (c1,u1) := box[1]?.getD (0,0)
  let (c2,u2) := box[2]?.getD (0,0)
  let (c3,u3) := box[3]?.getD (0,0)
  let x := ordinaryFn .j7 0
  let y := ordinaryFn .j7 1
  let z := ordinaryFn .j7 2
  let w := ordinaryFn .j7 3
  let D := x+y+z+w
  let e := epsilonFn .j7
  let B0 := relaxedThresholdFn .j7
  let Y := capYFn .j7
  let f0 := weight fun j => (0,0,0,j)
  let f1 := weight fun j => (0,0,j,-j)
  let f2 := weight fun j => (0,0,1,-j)
  let f3 := weight fun j => (0,1,-1-j,j)
  let b1 := bracketFnBalanced .j7 (crossWeight f3) (4096-c0)
  let b2 := bracketFnBalanced .j7 (crossWeight f2) (4096-c1)
  let b3 := bracketFnBalanced .j7 (crossWeight f1) (4096-c2)
  let b4 := bracketFnBalanced .j7 (crossWeight f0) (4096-c3)
  let cap := D+e+b1+b2
  commonRowsFn .j7 ++ #[constant6Fn .j7 (1000*l)-D, D-constant6Fn .j7 (1000*h),
    x+z-first6Fn .j7 (1000*g0), first6Fn .j7 (1000*g1)-x-y-z,
    x-bracketFnBalanced .j7 f0 u0-e, y-bracketFnBalanced .j7 f1 u1, z-bracketFnBalanced .j7 f2 u2, w-bracketFnBalanced .j7 f3 u3,
    first6Fn .j7 (1000*g1)-bracketFnBalanced .j7 wtT u0-e, x+y-constant6Fn .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6Fn .j7 410000+x+y]

def gridRowsFnBalanced : (s : System) → ℕ → GridBox (Fin s.ncut) → Array (Row s)
  | .j2, _, b => (rowsJ2FnBalanced (Array.ofFn b)).map (rowOf .j2)
  | .j5, i, b => gridRows .j5 i b
  | .j7, i, b => (rowsJ7FnBalanced i (Array.ofFn b)).map (rowOf .j7)


theorem bracketFnBalanced_eq (s : System) (f : Weight) (k : ℕ) :
    bracketFnBalanced s f k=bracketFn s f k := by
  simp only [bracketFnBalanced,bracketFn,prefixBalanced12_eq]

theorem rowsJ2FnBalanced_eq (B : CutBox) : rowsJ2FnBalanced B=rowsJ2Fn B := by
  simp only [rowsJ2FnBalanced,rowsJ2Fn,bracketFnBalanced_eq]

theorem rowsJ7FnBalanced_eq (i : ℕ) (B : CutBox) : rowsJ7FnBalanced i B=rowsJ7Fn i B := by
  simp only [rowsJ7FnBalanced,rowsJ7Fn,bracketFnBalanced_eq]

theorem gridRowsFnBalanced_eq (s : System) (i : ℕ) (B : GridBox (Fin s.ncut)) :
    gridRowsFnBalanced s i B=gridRows s i B := by
  rw [← gridRowsFn_eq]
  cases s <;> simp only [gridRowsFnBalanced,gridRowsFn,rowsJ2FnBalanced_eq,rowsJ7FnBalanced_eq]

#print axioms gridRowsFnBalanced_eq
end HTTrees.Section8
