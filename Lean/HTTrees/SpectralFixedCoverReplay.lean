module

public import HTTrees.SpectralFixedCentered

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

def gf10Checker (r : DualRow) (B : Box (Fin 2)) (_ : Bool) : Bool :=
  certifiedFixed (Expr.g10Expr r) B

def gf11Checker (r : DualRow) (x g : ℚ) (B : Box (Fin 3)) (w : Bool) : Bool :=
  if w then skipG11 B else certifiedFixed (Expr.g11Expr r x g) B

theorem gf10Cover_sound {r : DualRow} {Q : Box (Fin 2)} {T : Cover (Fin 2) Bool}
    (h : T.valid (fun B w=>gf10Checker r B w=true) Q) {z : Fin 2→ℚ} (hz : Q.Contains z) :
    0<g10 r (z 0) (z 1) := by
  rw [← Expr.eval_g10Expr]
  by_contra! hbad
  apply Cover.sound (fun B w=>gf10Checker r B w=true) (fun z=> (Expr.g10Expr r).eval z ≤ 0) ?_ T h hz hbad
  intro B w hw y hy
  exact not_le_of_gt (certifiedFixed_sound hw hy)

theorem gf11Cover_sound {r : DualRow} {x g : ℚ} {Q : Box (Fin 3)} {T : Cover (Fin 3) Bool}
    (h : T.valid (fun B w=>gf11Checker r x g B w=true) Q) {z : Fin 3→ℚ}
    (hz : Q.Contains z) (hf : feasibleG11 z) : 0<g11 r x g (z 0) (z 1) (z 2) := by
  rw [← Expr.eval_g11Expr]
  by_contra! hbad
  apply Cover.sound (fun B w=>gf11Checker r x g B w=true)
    (fun z=>feasibleG11 z ∧ (Expr.g11Expr r x g).eval z ≤ 0) ?_ T h hz ⟨hf,hbad⟩
  intro B w hw y hy ⟨hF,hBad⟩
  cases w
  · exact (not_le_of_gt (certifiedFixed_sound hw hy)) hBad
  · exact (skipG11_sound hw hy) hF

#print axioms gf10Cover_sound
#print axioms gf11Cover_sound
end HTTrees.SpectralCert
