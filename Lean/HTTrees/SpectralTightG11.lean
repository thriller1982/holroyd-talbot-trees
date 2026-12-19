module

public import HTTrees.SpectralFixedCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

/-- Algebraically identical G11 expression with the repeated occurrences
of a and b combined before evaluating interval slopes. -/
def Expr.g11TightExpr (r : DualRow) (x g : ℚ) : Expr (Fin 3) :=
  let a := var 0
  let b := var 1
  let v := var 2
  let V := .con x-a*.con g
  let B := 1-a
  let C := b-2+a
  let X := .con x+(.con (1/2)-a)/.con (61234/100000)-.con (53/100)*v
  let J := .con r.I+.con r.A*(a-.con (362/1000))+.con r.D*(.con (1/(362/1000))-b)+.con r.E*v
  let L := (J*(.con (1-x)-.con (1-g)*a))*(b-2+X)-
    (B*V)*(1+.con (13/4)*a-(b-2)-.con (21/4)*X)
  17*B^3*C*V^2-L^2

theorem Expr.eval_g11TightExpr (r : DualRow) (x g : ℚ) (a : Fin 3→ℚ) :
    eval a (g11TightExpr r x g)=g11 r x g (a 0) (a 1) (a 2) := by
  simp [g11TightExpr,g11,rowJ,Expr.eval]
  congr 1
  congr 1
  all_goals ring

def gf11TightChecker (r : DualRow) (x g : ℚ) (B : Box (Fin 3)) (w : Bool) : Bool :=
  if w then skipG11 B else certifiedFixed (Expr.g11TightExpr r x g) B

theorem gf11TightCover_sound {r : DualRow} {x g : ℚ} {Q : Box (Fin 3)} {T : Cover (Fin 3) Bool}
    (h : T.valid (fun B w=>gf11TightChecker r x g B w=true) Q) {z : Fin 3→ℚ}
    (hz : Q.Contains z) (hf : feasibleG11 z) : 0<g11 r x g (z 0) (z 1) (z 2) := by
  rw [← Expr.eval_g11TightExpr]
  by_contra! hbad
  apply Cover.sound (fun B w=>gf11TightChecker r x g B w=true)
    (fun z=>feasibleG11 z ∧ (Expr.g11TightExpr r x g).eval z ≤ 0) ?_ T h hz ⟨hf,hbad⟩
  intro B w hw y hy ⟨hF,hBad⟩
  cases w
  · exact (not_le_of_gt (certifiedFixed_sound hw hy)) hBad
  · exact (skipG11_sound hw hy) hF

#print axioms Expr.eval_g11TightExpr
#print axioms gf11TightCover_sound
end HTTrees.SpectralCert
