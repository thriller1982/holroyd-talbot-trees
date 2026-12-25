module

public import HTTrees.Section8RowsFn
public import HTTrees.Section8PrefixMemo

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

def bracketFnMemo (s : System) (f : Weight) (k : Nat) : ℕ→Int :=
  let p := prefixMemo12 k
  fun i =>
    if i < s.nvar then 0 else
      let g : Int := (i-s.nvar)/16
      let j : Int := (i-s.nvar)%16
      if j = 15 then 0 else
        let oneTerm := fun power : Int => if j-power < 0 then 0 else
          f g power * p[(j-power).toNat]?.getD 0
        scale * (oneTerm (-1) + oneTerm 0 + oneTerm 1 + oneTerm 2 +
          if j = 0 && k = 4096 then 5 * f g (-1) else 0)

def rowsJ2FnMemo (box : CutBox) : Array (ℕ→Int) :=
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
  let cap := bracketFnMemo .j2 f3 (4096-cl)
  let K := constant6Fn .j2 489000
  commonRowsFn .j2 ++ #[
    y+u+w-constant6Fn .j2 430000, K-D, y+z-constant6Fn .j2 410000,
    K-y-bracketFnMemo .j2 f1 c-bracketFnMemo .j2 f2 c-eps, y-bracketFnMemo .j2 f0 c,
    u-bracketFnMemo .j2 f1 s, w-bracketFnMemo .j2 f2 s, z-bracketFnMemo .j2 f1 (4096-sl),
    u+z-bracketFnMemo .j2 f1 h-bracketFnMemo .j2 f1 (4096-hl)-eps,
    K-y-w-bracketFnMemo .j2 f1 h-eps, B0-D-cap-eps, Y-D-cap-eps]

def rowsJ7FnMemo (idx : Nat) (box : CutBox) : Array (ℕ→Int) :=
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
  let b1 := bracketFnMemo .j7 (crossWeight f3) (4096-c0)
  let b2 := bracketFnMemo .j7 (crossWeight f2) (4096-c1)
  let b3 := bracketFnMemo .j7 (crossWeight f1) (4096-c2)
  let b4 := bracketFnMemo .j7 (crossWeight f0) (4096-c3)
  let cap := D+e+b1+b2
  commonRowsFn .j7 ++ #[constant6Fn .j7 (1000*l)-D, D-constant6Fn .j7 (1000*h),
    x+z-first6Fn .j7 (1000*g0), first6Fn .j7 (1000*g1)-x-y-z,
    x-bracketFnMemo .j7 f0 u0-e, y-bracketFnMemo .j7 f1 u1, z-bracketFnMemo .j7 f2 u2, w-bracketFnMemo .j7 f3 u3,
    first6Fn .j7 (1000*g1)-bracketFnMemo .j7 wtT u0-e, x+y-constant6Fn .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6Fn .j7 410000+x+y]

def gridRowsFnMemo : (s : System) → ℕ → GridBox (Fin s.ncut) → Array (Row s)
  | .j2, _, b => (rowsJ2FnMemo (Array.ofFn b)).map (rowOf .j2)
  | .j5, i, b => gridRows .j5 i b
  | .j7, i, b => (rowsJ7FnMemo i (Array.ofFn b)).map (rowOf .j7)


theorem bracketFnMemo_eq (s : System) (f : Weight) (k : ℕ) :
    bracketFnMemo s f k=bracketFn s f k := by
  simp only [bracketFnMemo,bracketFn,prefixMemo12_eq]

theorem rowsJ2FnMemo_eq (B : CutBox) : rowsJ2FnMemo B=rowsJ2Fn B := by
  simp only [rowsJ2FnMemo,rowsJ2Fn,bracketFnMemo_eq]

theorem rowsJ7FnMemo_eq (i : ℕ) (B : CutBox) : rowsJ7FnMemo i B=rowsJ7Fn i B := by
  simp only [rowsJ7FnMemo,rowsJ7Fn,bracketFnMemo_eq]

theorem gridRowsFnMemo_eq (s : System) (i : ℕ) (B : GridBox (Fin s.ncut)) :
    gridRowsFnMemo s i B=gridRows s i B := by
  rw [← gridRowsFn_eq]
  cases s <;> simp only [gridRowsFnMemo,gridRowsFn,rowsJ2FnMemo_eq,rowsJ7FnMemo_eq]

#print axioms gridRowsFnMemo_eq
end HTTrees.Section8
