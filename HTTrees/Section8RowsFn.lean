module

public import HTTrees.Section8Coverage
public import HTTrees.Section8RowFunction
public import HTTrees.Section8ReplaySparse

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

def ordinaryFn (s : System) (j : Nat) : ℕ→Int := fun i => if i = j then scale else 0

def momentFn (s : System) (p : Nat) (c : Int) (group : Option Nat := none) : ℕ→Int :=
  fun i =>
    if i < s.nvar then 0 else
      if (i - s.nvar) % 16 = p ∧ (group = none ∨ group = some ((i-s.nvar)/16)) then c else 0

def constant6Fn (s : System) (n : Int) : ℕ→Int := momentFn s 0 (n * 30617)
def first6Fn (s : System) (n : Int) : ℕ→Int := momentFn s 1 (n * 30617)

def capYFn (s : System) : ℕ→Int := momentFn s 0 scale (some 1)
def epsilonFn (s : System) : ℕ→Int := constant6Fn s 2

/-- Average lower threshold from (J8): q₀(a)+.52 d̄,
with denominator of .61234 canceled in the common integer scale. -/
def relaxedThresholdFn (s : System) : ℕ→Int :=
  momentFn s 0 (scale - 25000*1000000) + momentFn s 1 (50000*1000000) + momentFn s 15 (520000*30617)

def commonRowsFn (s : System) : Array (ℕ→Int) :=
  let base := #[constant6Fn s 362000 - first6Fn s 1000000,
    first6Fn s 1000000 + momentFn s 15 (340000*30617) - constant6Fn s 387660,
    momentFn s 2 scale - first6Fn s 387660]
  if s = .j5 then base else base.push (capYFn s - constant6Fn s 820000)

def bracketFn (s : System) (f : Weight) (k : Nat) : ℕ→Int :=
  let p := prefixVector 12 k
  fun i =>
    if i < s.nvar then 0 else
      let g : Int := (i-s.nvar)/16
      let j : Int := (i-s.nvar)%16
      if j = 15 then 0 else
        let oneTerm := fun power : Int => if j-power < 0 then 0 else
          f g power * p[(j-power).toNat]?.getD 0
        scale * (oneTerm (-1) + oneTerm 0 + oneTerm 1 + oneTerm 2 +
          if j = 0 && k = 4096 then 5 * f g (-1) else 0)

def rowsJ2Fn (box : CutBox) : Array (ℕ→Int) :=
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
  let cap := bracketFn .j2 f3 (4096-cl)
  let K := constant6Fn .j2 489000
  commonRowsFn .j2 ++ #[
    y+u+w-constant6Fn .j2 430000, K-D, y+z-constant6Fn .j2 410000,
    K-y-bracketFn .j2 f1 c-bracketFn .j2 f2 c-eps, y-bracketFn .j2 f0 c,
    u-bracketFn .j2 f1 s, w-bracketFn .j2 f2 s, z-bracketFn .j2 f1 (4096-sl),
    u+z-bracketFn .j2 f1 h-bracketFn .j2 f1 (4096-hl)-eps,
    K-y-w-bracketFn .j2 f1 h-eps, B0-D-cap-eps, Y-D-cap-eps]

def rowsJ7Fn (idx : Nat) (box : CutBox) : Array (ℕ→Int) :=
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
  let b1 := bracketFn .j7 (crossWeight f3) (4096-c0)
  let b2 := bracketFn .j7 (crossWeight f2) (4096-c1)
  let b3 := bracketFn .j7 (crossWeight f1) (4096-c2)
  let b4 := bracketFn .j7 (crossWeight f0) (4096-c3)
  let cap := D+e+b1+b2
  commonRowsFn .j7 ++ #[constant6Fn .j7 (1000*l)-D, D-constant6Fn .j7 (1000*h),
    x+z-first6Fn .j7 (1000*g0), first6Fn .j7 (1000*g1)-x-y-z,
    x-bracketFn .j7 f0 u0-e, y-bracketFn .j7 f1 u1, z-bracketFn .j7 f2 u2, w-bracketFn .j7 f3 u3,
    first6Fn .j7 (1000*g1)-bracketFn .j7 wtT u0-e, x+y-constant6Fn .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6Fn .j7 410000+x+y]

theorem rowOf_ordinaryFn (s : System) (j : ℕ) : rowOf s (ordinaryFn s j)=ordinary s j := rfl
theorem rowOf_momentFn (s : System) (p : ℕ) (c : Int) (g : Option Nat) :
    rowOf s (momentFn s p c g)=moment s p c g := rfl
theorem rowOf_constant6Fn (s : System) (n : Int) : rowOf s (constant6Fn s n)=constant6 s n := rfl
theorem rowOf_first6Fn (s : System) (n : Int) : rowOf s (first6Fn s n)=first6 s n := rfl
theorem rowOf_capYFn (s : System) : rowOf s (capYFn s)=capY s := rfl
theorem rowOf_epsilonFn (s : System) : rowOf s (epsilonFn s)=epsilon s := rfl
theorem rowOf_bracketFn (s : System) (f : Weight) (k : ℕ) :
    rowOf s (bracketFn s f k)=bracket s f k := rfl

theorem rowOf_relaxedThresholdFn (s : System) :
    rowOf s (relaxedThresholdFn s)=relaxedThreshold s := by
  simp only [relaxedThresholdFn,relaxedThreshold,rowOf_add,rowOf_momentFn]

theorem commonRowsFn_map (s : System) : (commonRowsFn s).map (rowOf s)=commonRows s := by
  cases s <;> simp [commonRowsFn,commonRows,rowOf_sub,rowOf_add,rowOf_constant6Fn,rowOf_first6Fn,
    rowOf_capYFn,rowOf_momentFn]

theorem rowsJ2Fn_map (box : CutBox) : (rowsJ2Fn box).map (rowOf .j2)=rowsJ2 box := by
  simp only [rowsJ2Fn,rowsJ2,Array.map_append,commonRowsFn_map,List.map_toArray,List.map_cons,List.map_nil,
    rowOf_add,rowOf_sub,rowOf_ordinaryFn,rowOf_constant6Fn,rowOf_bracketFn,rowOf_epsilonFn,
    rowOf_capYFn,rowOf_relaxedThresholdFn]

theorem rowsJ7Fn_map (idx : ℕ) (box : CutBox) : (rowsJ7Fn idx box).map (rowOf .j7)=rowsJ7 idx box := by
  simp only [rowsJ7Fn,rowsJ7,Array.map_append,commonRowsFn_map,List.map_toArray,List.map_cons,List.map_nil,
    rowOf_add,rowOf_sub,rowOf_ordinaryFn,rowOf_constant6Fn,rowOf_first6Fn,rowOf_bracketFn,rowOf_epsilonFn,
    rowOf_capYFn,rowOf_relaxedThresholdFn]

def gridRowsFn : (s : System) → ℕ → GridBox (Fin s.ncut) → Array (Row s)
  | .j2, _, b => (rowsJ2Fn (Array.ofFn b)).map (rowOf .j2)
  | .j5, i, b => gridRows .j5 i b
  | .j7, i, b => (rowsJ7Fn i (Array.ofFn b)).map (rowOf .j7)

theorem gridRowsFn_eq (s : System) (i : ℕ) (B : GridBox (Fin s.ncut)) :
    gridRowsFn s i B=gridRows s i B := by
  cases s <;> simp only [gridRowsFn,gridRows,buildRows,rowsJ2Fn_map,rowsJ7Fn_map]

#print axioms gridRowsFn_eq
end HTTrees.Section8
