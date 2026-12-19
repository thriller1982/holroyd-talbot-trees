module

public import HTTrees.Section8Rows
public import HTTrees.PackedRows
public import HTTrees.BoxCover

@[expose] public section

namespace HTTrees.Section8

def factor (b h v i j : Nat) : Int :=
  if v = 14 then
    if h = 15 then (6 + (b : Int) + i) * j else 366
  else
    (if v < h ∧ h < 15 then 61 * ((b : Int) + i) else 366) - 6 * (v : Int) * j

def momentStep (b h v : Nat) (a : Array Int) : Array Int :=
  Array.ofFn fun idx : Fin 256 =>
    let y := idx.val / 16
    let z := idx.val % 16
    let term := fun i j =>
      if i ≤ y && j ≤ z then
        factor b h v i j * a[(y-i)*16+(z-j)]?.getD 0
      else 0
    term 0 0 + term 0 1 + term 1 0 + term 1 1

def momentGrid (b h : Nat) : Array Int :=
  (List.range 15).foldl (fun a v => momentStep b h v a)
    (Array.ofFn fun i : Fin 256 => if i = 0 then 1 else 0)

def atomColumns : Array (Array Int) :=
  ((List.range 3).map fun b =>
    let grids : Array (Array Int) := Array.ofFn fun h : Fin 16 => momentGrid b h
    Array.ofFn fun i : Fin 256 =>
      Array.ofFn fun h : Fin 16 => ((grids[h.val]?.getD #[])[i.val]?.getD 0)).foldl (· ++ ·) #[]

/-- Sparse nonzero multipliers indexed by the exact row numbers. -/
abbrev Witness := Array (Nat × Int)

def weightedRow (s : System) (rows : Array (Row s)) (w : Witness) : Row s :=
  rowOf s fun j => w.foldl (fun v (i,c) => v + c * ((rows[i]?.map (·.get j)).getD 0)) 0

def checkWitness (s : System) (atoms : Array (Array Int)) (rows : Array (Row s))
    (w : Witness) : Bool := Id.run do
  unless !w.isEmpty && w.all (fun r => r.1 < rows.size && r.2 > 0) do return false
  let W := w.foldl (fun x p => x+p.2) 0
  let vec := weightedRow s rows w
  let penalty := (List.range s.nvar).foldl (fun n i => n + max 0 (-vec.get i)) 0
  for g in [0:s.groups] do
    let base := s.nvar+g*16
    let nz := ((List.range 16).map fun j =>
      (j,vec.get (base+j) - if j=0 then penalty else 0)).filter (·.2 != 0)
    for col in atoms do
      let v := nz.foldl (fun val (i,c) => val+c*col[i]?.getD 0) 0
      if 10000000*v < scale*W*col[0]?.getD 0 then return false
  return true

def startBox (s : System) : CutBox := Array.replicate s.ncut (0,4096)

def halveBox (B : CutBox) (i : Nat) (right : Bool) : CutBox :=
  let (l,u) := B[i]?.getD (0,0)
  let m := (l+u)/2
  B.setIfInBounds i (if right then (m,u) else (l,m))

def witnessBox (s : System) (p : String) : CutBox :=
  (p.toList.zipIdx).foldl (fun B (c,d) => halveBox B (d % s.ncut) (c = '1')) (startBox s)

def replayLeaf (atoms : Array (Array Int)) (s : System) (idx : Nat) (p : String) (w : Witness) :
    Bool :=
  checkWitness s atoms (buildRows s idx (witnessBox s p)) w

end HTTrees.Section8
