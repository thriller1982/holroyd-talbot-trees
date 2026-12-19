module

public import HTTrees.DyadicPrefixArray

@[expose] public section

namespace HTTrees.Section8

def scale : Int := 1000000 * 30617

inductive System where
  | j2 | j5 | j7
  deriving DecidableEq, BEq, Repr

def System.nvar : System → Nat
  | .j5 => 2
  | _ => 4

def System.groups : System → Nat
  | .j5 => 1
  | _ => 2

def System.ncut : System → Nat
  | .j2 => 3
  | .j5 => 2
  | .j7 => 4

def System.width (s : System) : Nat := s.nvar + 16 * s.groups

structure Row (s : System) where
  entries : Array Int
  deriving Repr

def Row.get (r : Row s) (i : Nat) : Int := r.entries[i]?.getD 0

def rowOf (s : System) (f : Nat → Int) : Row s :=
  ⟨Array.ofFn fun i : Fin s.width => f i⟩

instance : Add (Row s) := ⟨fun r u => rowOf s fun i => r.get i + u.get i⟩
instance : Sub (Row s) := ⟨fun r u => rowOf s fun i => r.get i - u.get i⟩
instance : Neg (Row s) := ⟨fun r => rowOf s fun i => -r.get i⟩

/-- All rows are integer multiples of the corresponding inequalities.
A number supplied to moment is already multiplied by the common scale. -/
def ordinary (s : System) (j : Nat) : Row s := rowOf s fun i => if i = j then scale else 0

def moment (s : System) (p : Nat) (c : Int) (group : Option Nat := none) : Row s :=
  rowOf s fun i =>
    if i < s.nvar then 0 else
      if (i - s.nvar) % 16 = p ∧ (group = none ∨ group = some ((i-s.nvar)/16)) then c else 0

def constant6 (s : System) (n : Int) : Row s := moment s 0 (n * 30617)
def first6 (s : System) (n : Int) : Row s := moment s 1 (n * 30617)

def capY (s : System) : Row s := moment s 0 scale (some 1)
def epsilon (s : System) : Row s := constant6 s 2

/-- Average lower threshold from (J8): q₀(a)+.52 d̄,
with denominator of .61234 canceled in the common integer scale. -/
def relaxedThreshold (s : System) : Row s :=
  moment s 0 (scale - 25000*1000000) + moment s 1 (50000*1000000) + moment s 15 (520000*30617)

def commonRows (s : System) : Array (Row s) :=
  let base := #[constant6 s 362000 - first6 s 1000000,
    first6 s 1000000 + moment s 15 (340000*30617) - constant6 s 387660,
    moment s 2 scale - first6 s 387660]
  if s = .j5 then base else base.push (capY s - constant6 s 820000)

/-- Weight coefficients listed in degrees -1, 0, 1, 2. -/
abbrev Weight := Int → Int → Int

def weight (f : Int → Int × Int × Int × Int) : Weight := fun j k =>
  let w := f j
  if k = -1 then w.1 else if k = 0 then w.2.1 else if k = 1 then w.2.2.1 else
  if k = 2 then w.2.2.2 else 0

def wtT : Weight := weight (fun _ => (0,0,1,0))
def wtQ : Weight := weight (fun _ => (0,1,-1,0))
def wtQ2T : Weight := weight (fun _ => (1,-2,1,0))

/-- The coefficient of the selected moment after multiplication by the
dyadic prefix. The only possible Laurent remainder is the isolated 1/t
term at the full cut; it contributes 5 to the constant slot. -/
def bracket (s : System) (f : Weight) (k : Nat) : Row s :=
  let p := prefixVector 12 k
  rowOf s fun i =>
    if i < s.nvar then 0 else
      let g : Int := (i-s.nvar)/16
      let j : Int := (i-s.nvar)%16
      if j = 15 then 0 else
        let oneTerm := fun power : Int => if j-power < 0 then 0 else
          f g power * p[(j-power).toNat]?.getD 0
        scale * (oneTerm (-1) + oneTerm 0 + oneTerm 1 + oneTerm 2 +
          if j = 0 && k = 4096 then 5 * f g (-1) else 0)

def j4 : Array (Int × Int × Int × Int) :=
  #[(430,440,655,840),(440,450,665,850),(450,460,680,870),
    (460,470,690,880),(470,480,705,890),(480,489,720,910)]

abbrev CutBox := Array (Nat × Nat)

def rowsJ2 (box : CutBox) : Array (Row .j2) :=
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
  let cap := bracket .j2 f3 (4096-cl)
  let K := constant6 .j2 489000
  commonRows .j2 ++ #[
    y+u+w-constant6 .j2 430000, K-D, y+z-constant6 .j2 410000,
    K-y-bracket .j2 f1 c-bracket .j2 f2 c-eps, y-bracket .j2 f0 c,
    u-bracket .j2 f1 s, w-bracket .j2 f2 s, z-bracket .j2 f1 (4096-sl),
    u+z-bracket .j2 f1 h-bracket .j2 f1 (4096-hl)-eps,
    K-y-w-bracket .j2 f1 h-eps, B0-D-cap-eps, Y-D-cap-eps]

def rowsJ5 (idx : Nat) (box : CutBox) : Array (Row .j5) :=
  let (l,h,g0,g1) := j4[idx]?.getD (0,0,0,0)
  let (sl,s) := box[0]?.getD (0,0)
  let (pl,p) := box[1]?.getD (0,0)
  let x := ordinary .j5 0
  let y := ordinary .j5 1
  let D := x+y
  commonRows .j5 ++ #[constant6 .j5 (1000*l)-D, D-constant6 .j5 (1000*h),
    first6 .j5 (1000*g0)-x, x-first6 .j5 (1000*g1), x-bracket .j5 wtT s,
    y-bracket .j5 wtQ p,
    relaxedThreshold .j5-D-bracket .j5 wtQ2T (4096-sl)-bracket .j5 wtQ (4096-pl)]

def crossWeight (w : Weight) : Weight := fun j k => w j (k+1) - w j k

def rowsJ7 (idx : Nat) (box : CutBox) : Array (Row .j7) :=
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
  let b1 := bracket .j7 (crossWeight f3) (4096-c0)
  let b2 := bracket .j7 (crossWeight f2) (4096-c1)
  let b3 := bracket .j7 (crossWeight f1) (4096-c2)
  let b4 := bracket .j7 (crossWeight f0) (4096-c3)
  let cap := D+e+b1+b2
  commonRows .j7 ++ #[constant6 .j7 (1000*l)-D, D-constant6 .j7 (1000*h),
    x+z-first6 .j7 (1000*g0), first6 .j7 (1000*g1)-x-y-z,
    x-bracket .j7 f0 u0-e, y-bracket .j7 f1 u1, z-bracket .j7 f2 u2, w-bracket .j7 f3 u3,
    first6 .j7 (1000*g1)-bracket .j7 wtT u0-e, x+y-constant6 .j7 410000,
    B0-cap-b3-b4, Y-cap-b3-b4, B0-cap-constant6 .j7 410000+x+y]

def buildRows (s : System) (idx : Nat) (B : CutBox) : Array (Row s) :=
  match s with
  | .j2 => rowsJ2 B
  | .j5 => rowsJ5 idx B
  | .j7 => rowsJ7 idx B

end HTTrees.Section8
