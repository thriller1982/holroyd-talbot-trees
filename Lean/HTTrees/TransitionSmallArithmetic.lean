module

public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

/-- Binomial coefficient evaluator using a linear-time recurrence in the kernel. -/
def transitionFastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

@[simp] theorem transitionFastChoose_eq (n k : ℕ) : transitionFastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Count a specified prefix under a binomial slice. Infeasible successes
or failures give zero, before any truncated subtraction. -/
def transitionPrefix (K B a b : ℕ) : ℕ :=
  if a≤K ∧ b≤B then transitionFastChoose (K+B-a-b) (K-a) else 0

def transitionTemplateCount (K B d j : ℕ) : ℕ :=
  (∑ i ∈ Finset.range d, (transitionPrefix K B (i+1) i +
     transitionPrefix K B (i+1) (i+1))) + j*transitionPrefix K B d d

def transitionTemplateValue (K B d j : ℕ) : ℚ :=
  (transitionTemplateCount K B d j : ℚ)/(transitionFastChoose (K+B) K : ℚ)

def transitionValueMinusSlope (r d j K l : ℕ) : ℚ :=
  transitionTemplateValue K (r-1+j) d j - (l : ℚ)/100 * ((K : ℚ)/(K+(r-1+j) : ℕ))

/-- The extra candidate zero is harmless and still gives an upper bound. -/
def transitionIntercept (r d j l : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => max (transitionIntercept r d j l k) (transitionValueMinusSlope r d j k l)

theorem transitionValueMinusSlope_le_intercept {r d j K l : ℕ} (h : K<r) :
    transitionValueMinusSlope r d j K l ≤ transitionIntercept r d j l r := by
  suffices H : ∀ m : ℕ, K < m → transitionValueMinusSlope r d j K l ≤ transitionIntercept r d j l m from H r h
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rw [transitionIntercept.eq_2]
    by_cases hK : K = m
    · subst K; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

def transitionW (r : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 2*r
  | 2 => (transitionFastChoose (2*r+1) 2 : ℚ)-4*r+1
  | 3 => (transitionFastChoose (2*r+2) 3 : ℚ)-2*r*(4*r-1)+4*r-2
  | k+4 => ((2*r-5*(k+3) : ℕ) : ℚ)*transitionW r (k+3)/((k+4 : ℕ) : ℚ)

def transitionP (r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range r, transitionW r j * (transitionFastChoose (2*r-1-j) (r-1-j) : ℚ)

def transitionEta (r : ℕ) : ℚ := ((r : ℚ)-2)/(4*r-4)

def transitionSmallA (r : ℕ) : ℚ := if r=4 then 76/274 else 38766/100000-35/(100*r)

def transitionSmallL (r : ℕ) : ℚ := min (transitionSmallA r) (29/100)

def transitionSmallError (r mode : ℕ) : ℕ :=
  if mode=0 then 2*(transitionFastChoose (2*r-2) (r-2)+1)
  else if r=4 then (if mode=1 then 2 else 17)
  else (if mode=1 then transitionFastChoose (2*r-4) (r-4) else transitionFastChoose (2*r-2) (r-2))
    +transitionFastChoose (2*r-6) (r-5)+2

def transitionSmallBC (r d mode l : ℕ) : ℚ × ℚ :=
  let c0 := transitionIntercept r d 0 l r
  let c1 := transitionIntercept r d 1 l r
  let D := max (c1-c0) 0
  if mode=0 then (1,c1) else if mode=1 then (1-D,c0) else (1,c0+(45/100)*D)

def transitionSmallGap (r d mode side l : ℕ) : ℚ :=
  let (B,C) := transitionSmallBC r d mode l
  let L := transitionSmallL r
  let A := transitionSmallA r
  let lam : ℚ := (l : ℚ)/100
  let q (u : ℚ) := 1-(1/2-u)/(61234/100000)+53/(100*r)
  if side=0 then B/(1+L+4/(27*((r : ℚ)-1)))-lam*L-C
  else min (B*q L-lam*L-C) (B*q A-lam*A-C)

def transitionSmallTest (r d mode side l : ℕ) : Bool :=
  let scale := if mode=1 then transitionP r*transitionEta r else transitionP r
  decide (l≤250 ∧ 0<(transitionSmallBC r d mode l).1 ∧
    (transitionSmallError r mode : ℚ)<transitionSmallGap r d mode side l*scale)

def transitionSmallRankCheck (r : ℕ) (rows : Array (Array Nat)) : Bool :=
  decide (((70/100 : ℚ)-45/100)*transitionP r > transitionSmallError r 2 ∧
    (5≤r → (45/100 : ℚ)*transitionP r > transitionFastChoose (2*r+3) (r-1))) &&
  (List.range r).all fun d0 =>
    let d := d0+1
    (List.range 3).all fun mode =>
      (List.range 2).all fun side =>
        (mode==0 && !(d==r)) ||
        (side==1 && decide (transitionSmallA r<29/100)) ||
        transitionSmallTest r d mode side ((rows[d0]?.getD #[])[2*mode+side]?.getD 0)

#print axioms transitionValueMinusSlope_le_intercept

end HTTrees.ForestAnalytic
