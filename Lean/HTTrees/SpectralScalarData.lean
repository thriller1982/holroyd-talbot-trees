module

public import HTTrees.SpectralCenteredCheck
public import HTTrees.SpectralDualFormulas
public import HTTrees.SpectralBudgetMoments
public import HTTrees.SpectralScalarClosure

@[expose] public section

namespace HTTrees.SpectralCert

open Separation ForestAnalytic
open scoped BigOperators

structure DualRow where
  etaLo : ℚ
  etaHi : ℚ
  I : ℚ
  A : ℚ
  D : ℚ
  E : ℚ
  y : ℚ
  w : ℚ
  yExtra : List ℚ

def rows : List DualRow := [
  ⟨0,2/100,27040/100000,125916/100000,10063/100000,75637/100000,1887/100000,3009/100000,
    [0,20484/100000,2067/100000,5593/100000,1834/100000,1395/100000]⟩,
  ⟨2/100,6/100,27170/100000,111430/100000,9611/100000,70155/100000,1898/100000,1944/100000,
    [7219/100000,15993/100000,893/100000,4711/100000,1654/100000,1218/100000]⟩,
  ⟨6/100,15/100,27279/100000,87113/100000,8960/100000,64812/100000,1914/100000,909/100000,
    [23250/100000,1631/100000,730/100000,3969/100000,1426/100000,994/100000]⟩,
  ⟨15/100,45/100,27170/100000,43203/100000,7978/100000,65765/100000,1239/100000,265/100000,
    [33898/100000,0,0,0,2497/100000,3999/100000]⟩]

def dualRow (i : Fin 4) : DualRow :=
  rows[i.val]?.getD ⟨0,0,0,0,0,0,0,0,[]⟩

def rowF (r : DualRow) (u : ℚ) : ℚ :=
  r.y*(u/(63/100))^9+∑ i∈Finset.range 6, (r.yExtra[i]?.getD 0)/(1-((i:ℚ)+8)/20)*
    max 0 (u-((i:ℚ)+8)/20)

def rowJ (r : DualRow) (a b v : ℚ) : ℚ :=
  r.I+r.A*(a-362/1000)+r.D*(1/(362/1000)-b)+r.E*v

def g10 (r : DualRow) (u v : ℚ) : ℚ :=
  let t := u/(1+u)
  let z := t*((u-v)/(1+u-v))
  t*(r.I+r.E*v)+r.A*(z-362/1000*t)+r.D*(t/(362/1000)-1)-
    (t-z)*spectralF ((u-v)/(1-v))+
    spectralDplus r.etaLo u v (rowF r)+spectralDminus r.etaHi u v (spectralNegativeTest r.w)

def g11 (r : DualRow) (x g a b v : ℚ) : ℚ :=
  let V := x-a*g
  let B := 1-a
  let C := b-2+a
  let T := b-2+x+(1/2-a)/(61234/100000)-(53/100)*v
  let L := rowJ r a b v*(B-V)*T-B*V*(B+(17/4)*C-(1+17/4)*T)
  17*B^3*C*V^2-L^2

namespace Expr

variable {ι : Type*}

def fExpr (r : DualRow) (u : Expr ι) : Expr ι :=
  .con r.y*(u/.con (63/100))^9 +
    (List.range 6).foldr (fun i z =>
      .con ((r.yExtra[i]?.getD 0)/(1-((i:ℚ)+8)/20))*.pos (u-.con (((i:ℚ)+8)/20))+z) 0

def gExpr (r : DualRow) (u : Expr ι) : Expr ι :=
  .con r.w*((.con (3/2))/(1+u))^20

def specExpr (u : Expr ι) : Expr ι := u^2+.con (17/4)*u^8

def g10Expr (r : DualRow) : Expr (Fin 2) :=
  let u := var 0
  let v := var 1
  let t := u/(1+u)
  let z := t*((u-v)/(1+u-v))
  let dp := (u-1)*fExpr r (u+v)+(.con r.etaLo-1+3*u)*t*fExpr r u+
    (1-u)*z*fExpr r (u-v)/3
  let dm := (1-u)*gExpr r (u+v)-(2+.con r.etaHi)*t*gExpr r u+
    (1-4*.con r.etaHi+u)*z*gExpr r (u-v)
  t*(.con r.I+.con r.E*v)+.con r.A*(z-.con (362/1000)*t)+
    .con r.D*(t/.con (362/1000)-1)-(t-z)*specExpr ((u-v)/(1-v))+dp+dm

def g11Expr (r : DualRow) (x g : ℚ) : Expr (Fin 3) :=
  let a := var 0
  let b := var 1
  let v := var 2
  let V := .con x-a*.con g
  let B := 1-a
  let C := b-2+a
  let T := b-2+.con x+(.con (1/2)-a)/.con (61234/100000)-.con (53/100)*v
  let J := .con r.I+.con r.A*(a-.con (362/1000))+.con r.D*(.con (1/(362/1000))-b)+.con r.E*v
  let L := J*(B-V)*T-B*V*(B+.con (17/4)*C-(1+.con (17/4))*T)
  17*B^3*C*V^2-L^2

@[simp] theorem eval_fExpr [DecidableEq ι] (x : ι→ℚ) (r : DualRow) (u : Expr ι) :
    eval x (fExpr r u)=rowF r (eval x u) := by
  simp [fExpr,rowF,Finset.sum_range_succ,Expr.eval,List.range_succ,List.foldr_append]
  <;> ring

@[simp] theorem eval_g10Expr (r : DualRow) (x : Fin 2→ℚ) :
    eval x (g10Expr r)=g10 r (x 0) (x 1) := by
  simp [g10Expr,g10,spectralDplus,spectralDminus,gExpr,specExpr,spectralF,spectralNegativeTest,Expr.eval]

@[simp] theorem eval_g11Expr (r : DualRow) (x g : ℚ) (a : Fin 3→ℚ) :
    eval a (g11Expr r x g)=g11 r x g (a 0) (a 1) (a 2) := by
  simp [g11Expr,g11,rowJ,Expr.eval]

end Expr

def rootG10 : Box (Fin 2) := ![(0,1),(0,1/62)]
def rootG11 : Box (Fin 3) := ![(362/1000,38766/100000),(24/10,46/10),(0,1/62)]

def feasibleG11 (x : Fin 3→ℚ) : Prop :=
  0  ≤  x 2 ∧ 0 < x 0 ∧ x 0  ≤  38766/100000-(35/100)*x 2 ∧ (1+x 2)/(x 0+x 2)  ≤  x 1

def skipG11 (B : Box (Fin 3)) : Bool :=
  decide (38766/100000-(35/100)*(B 2).1 < (B 0).1 ∨
    ((B 0).2  ≤  1 ∧ 0 < (B 0).2+(B 2).2 ∧ (B 1).2 < (1+(B 2).2)/((B 0).2+(B 2).2)))

theorem skipG11_sound {B : Box (Fin 3)} {x : Fin 3→ℚ} (h : skipG11 B=true) (hx : B.Contains x) :
    ¬ feasibleG11 x := by
  rintro ⟨hv,ha,haU,hb⟩
  rcases of_decide_eq_true h with H|⟨aU,den,hB⟩
  · linarith only [H,(hx 0).1,(hx 2).1,haU]
  · have H : (1+(B 2).2)/((B 0).2+(B 2).2)  ≤  (1+x 2)/(x 0+x 2) := by
      have P : 0 < x 0+x 2 := by linarith
      have Q : 0 < (B 0).2+x 2 := by linarith only [P,(hx 0).2]
      refine le_trans (b := (1+x 2)/((B 0).2+x 2)) ?_
        (div_le_div_of_nonneg_left (by linarith : 0 ≤ 1+x 2) P (by linarith only [(hx 0).2]))
      apply (div_le_div_iff₀ den Q).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr aU) (sub_nonneg.mpr (hx 2).2)]
    exact (not_lt_of_ge ((H.trans hb).trans (hx 1).2)) hB

#print axioms Expr.eval_g10Expr
#print axioms Expr.eval_g11Expr
#print axioms skipG11_sound
end HTTrees.SpectralCert
