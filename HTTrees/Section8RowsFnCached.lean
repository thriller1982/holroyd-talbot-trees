module

public import HTTrees.Section8BracketCacheF0
public import HTTrees.Section8BracketCacheF1
public import HTTrees.Section8BracketCacheF2
public import HTTrees.Section8BracketCacheF3
public import HTTrees.Section8BracketCacheC0
public import HTTrees.Section8BracketCacheC1
public import HTTrees.Section8BracketCacheC2
public import HTTrees.Section8BracketCacheC3
public import HTTrees.Section8BracketCacheT

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

def cacheJ7 : BracketTag → PrefixMemoTree
  | .j7F0 => cacheF0
  | .j7F1 => cacheF1
  | .j7F2 => cacheF2
  | .j7F3 => cacheF3
  | .j7C0 => cacheC0
  | .j7C1 => cacheC1
  | .j7C2 => cacheC2
  | .j7C3 => cacheC3
  | .j7T => cacheT
  | _ => .empty

theorem cacheJ7_ok (tag : BracketTag) : (cacheJ7 tag).flatten.all (bracketCacheCheck tag)=true := by
  cases tag
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cacheF0_ok
  · exact cacheF1_ok
  · exact cacheF2_ok
  · exact cacheF3_ok
  · exact cacheC0_ok
  · exact cacheC1_ok
  · exact cacheC2_ok
  · exact cacheC3_ok
  · exact cacheT_ok

def cachedJ7 (tag : BracketTag) (k : ℕ) := bracketCachedFn tag (cacheJ7 tag) k

theorem cachedJ7_eq (tag : BracketTag) (k : ℕ) : cachedJ7 tag k=bracketFnBalanced tag.sys tag.wt k :=
  bracketCachedFn_eq (cacheJ7_ok tag) k

def rowsJ7FnCached (idx : Nat) (box : CutBox) : Array (ℕ→Int) :=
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
  let b1 := cachedJ7 .j7C3 (4096-c0)
  let b2 := cachedJ7 .j7C2 (4096-c1)
  let b3 := cachedJ7 .j7C1 (4096-c2)
  let b4 := cachedJ7 .j7C0 (4096-c3)
  let cap := D+e+b1+b2
  commonRowsFn .j7 ++ #[constant6Fn .j7 (1000*l)-D, D-constant6Fn .j7 (1000*h),
    x+z-first6Fn .j7 (1000*g0), first6Fn .j7 (1000*g1)-x-y-z,
    x-cachedJ7 .j7F0 u0-e, y-cachedJ7 .j7F1 u1, z-cachedJ7 .j7F2 u2, w-cachedJ7 .j7F3 u3,
    first6Fn .j7 (1000*g1)-cachedJ7 .j7T u0-e, x+y-constant6Fn .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6Fn .j7 410000+x+y]

theorem rowsJ7FnCached_eq (idx : ℕ) (box : CutBox) :
    rowsJ7FnCached idx box=rowsJ7FnBalanced idx box := by
  simp only [rowsJ7FnCached,rowsJ7FnBalanced,cachedJ7_eq,BracketTag.sys,BracketTag.wt]

def gridRowsFnCached : (s : System) → ℕ → GridBox (Fin s.ncut) → Array (Row s)
  | .j2, i, b => gridRowsFnBalanced .j2 i b
  | .j5, i, b => gridRows .j5 i b
  | .j7, i, b => (rowsJ7FnCached i (Array.ofFn b)).map (rowOf .j7)

theorem gridRowsFnCached_eq (s : System) (i : ℕ) (B : GridBox (Fin s.ncut)) :
    gridRowsFnCached s i B=gridRows s i B := by
  rw [← gridRowsFnBalanced_eq]
  cases s <;> simp only [gridRowsFnCached,gridRowsFnBalanced,rowsJ7FnCached_eq]

#print axioms gridRowsFnCached_eq
end HTTrees.Section8
