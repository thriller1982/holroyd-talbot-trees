module

public import HTTrees.C1Bisection

@[expose] public section

namespace HTTrees.ForestAnalytic

def c1Epsilon (k : ℕ) : ℚ := if k≤1 then 1 else 1/(4*((k : ℚ)-1))

def c1FiniteRoot (r j i : ℕ) : ℚ :=
  c1Bisect (r-j : ℕ) (2*r-j : ℕ) (2*r-1-i : ℕ) (c1Epsilon (r-j)) 24 0 (1/2)

def c1TailRoot (j i : ℕ) : ℚ :=
  c1Bisect 160 (320-j : ℕ) (319-i : ℕ) (c1Epsilon 158) 24 0 (1/2)

def c1ReplayRoot (row j i : ℕ) : ℚ :=
  if row=160 then c1TailRoot j i else c1FiniteRoot row j i

def c1Survive (b : ℕ) : ℚ := (2/3)^b

def c1Hit (b : ℕ) : ℚ := 3*(1-c1Survive b)

def c1RoundDown (x : ℚ) : ℚ := ((x*16777216).floor : ℚ)/16777216

def c1RoundUp (x : ℚ) : ℚ := -c1RoundDown (-x)

structure C1ReplayCase where
  H : ℚ
  E : ℚ
  tau : ℚ
  deriving Repr, Inhabited

def c1ClipTest (cs : Array C1ReplayCase) (j : ℕ)
    (d t Rhi mlo mhi : ℚ) (forced : Bool) : ℕ → ℚ → ℚ → Bool
  | fuel, U, L =>
    let J := cs[j]!
    if L≥mhi ∨ U*J.tau<mlo then true else
    match fuel with
    | 0 => false
    | steps+1 =>
      let isS := j == 15
      let cand := (List.range 15).filter (fun b =>
        isS || decide (L≤cs[b]!.H*cs[b]!.tau*(1-c1Hit b*d-c1Survive b*mlo/J.tau)))
      if cand.isEmpty && !isS && (j == 0 || forced) then true else
      let B := cand.foldl (fun a z => max a cs[z]!.tau) 1
      let X := L/B
      let V := if isS then J.H*(1-X)/(1+J.H) else
        let C := cand.foldl (fun a z => max a cs[z]!.E) (if 0<j then cs[15]!.E else 0)
        let G := max (c1Hit j*d + (if forced || j == 0 then c1Survive j*X else 0)) ((2-C)*X)
        let G := if 0<j then max G (d+2*X/3) else G
        J.H*(1-G)
      let U' := min U (c1RoundUp V)
      let L' := max L (c1RoundDown ((t-J.E*U'-Rhi*mhi)/(1-Rhi)))
      c1ClipTest cs j d t Rhi mlo mhi forced steps U' L'

def c1ClipStart (cs : Array C1ReplayCase) (j : ℕ)
    (d t Rhi mlo mhi : ℚ) : Bool :=
  let c := cs[j]!
  let U := if j=15 then c.H/(1+c.H) else c.H*(1-c1Hit j*d)
  let L := max 0 (c1RoundDown ((t-c.E*U-Rhi*mhi)/(1-Rhi)))
  c1ClipTest cs j d t Rhi mlo mhi (decide (mhi≤d)) 12 U L

def c1IntervalTest (n tick : ℕ) (H E : Array ℚ) (tmax : ℚ) : Bool :=
  let tail := n == 160
  let r : ℚ := n
  let h := if tail then 1/2 else (r-1)/(2*r-1)
  let a := if tail then 1/2 else (r-2)/(2*r-2)
  let v : Array ℚ := #[1,1-a,if tail then 1/4 else (1-a)*(r-1)/(2*r-3)]
  let Rlo := c1SupportRatio r
  let Rhi := if tail then c1Rho else Rlo
  let t : ℚ := (tick : ℚ)/1000
  let top := t+1/1000
  let d := (1/2-top)/(1-c1Rho)-(53/100)/r
  let dplus := (1/2-t)/(1-c1Rho)-(if tail then 0 else (53/100)/r)
  let mlo := (t+(1-Rhi)*d)/2
  let mhi := (top+(1-Rlo)*dplus)/2
  if tmax<t ∨ top<d/(1-d)-1/(4*(r-1)) then true else
  let C9 := decide (1<(1+1/h)*d+(1+v[1]!+v[2]!)*(t-a*d))
  let C10 := [(3,0),(2,1),(1,3)].all (fun (k,l) =>
    (List.range (15-l)).all (fun b =>
      let b := l+b
      let u := if b=14 then h else H[k*b]!
      let e := if b=14 then a else E[k*b]!
      let Q := ((List.range (k-1)).map (fun i => v[i]!)).sum
      decide (1<(1+1/u)*d+Q*max d (t-e*d)+v[k-1]!*c1Hit b*d)))
  C9 && C10 && (
    if H[2]!<d*(1+H[2]!) then true else
    let W : ℚ := if tail then 475/10000 else
      (List.range (2*n-3)).foldl (fun acc j =>
        let i := j+3
        let b := min 14 ((i+1)/2)
        max acc (r*(E[i]!/Rlo-1)*H[i]!*(1-c1Hit b*d)/((i : ℚ)-2))) 0
    let C13 := decide (W/(t+(1/2-Rhi)*d)<1-top+(88/100)*(1/2-top)/(1-c1Rho)-(106/100)*(1-Rlo))
    let mult : ℕ := if 1<d*(2+1/H[0]!) then 1 else 2
    let cs : Array C1ReplayCase := ((List.range 15).map (fun b =>
      let hB := if b=14 then h else H[mult*b]!
      let eB := if b=14 then a else E[mult*b]!
      ⟨hB,eB,max 1 (eB/Rlo)⟩)).toArray.push ⟨H[2]!,min E[2]! Rhi,1⟩
    C13 && (List.range 16).all (fun j => c1ClipStart cs j d t Rhi mlo mhi))

def c1ScalarRowReplay (n : ℕ) : Bool :=
  let idx := List.range (max 40 (2*n))
  let H := (idx.map (c1ReplayRoot n 1)).toArray
  let E := (idx.map (c1ReplayRoot n 2)).toArray
  let tmax := if n=160 then c1Rho else
    min c1Rho (c1Bisect (n-1 : ℕ) (2*n-1 : ℕ) (2*n : ℕ) (c1Epsilon (n-1)) 24 0 (1/2))
  (List.range 98).all (fun j => c1IntervalTest n (290+j) H E tmax)

def c1FullScalarReplay : Bool := (List.range 158).all (fun j => c1ScalarRowReplay (j+3))

end HTTrees.ForestAnalytic
