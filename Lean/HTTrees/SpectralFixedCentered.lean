module

public import HTTrees.SpectralFixedJet

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def centerBox (B : Box ι) : Box ι := fun i=>point (midpoint B i)

def certifiedFixed (a : Expr ι) (B : Box ι) : Bool :=
  match a.fixedJet B with
  | none => false
  | some A =>
    if 0 < A.1.1 then true else
      match a.fixedJet (centerBox B) with
      | none => false
      | some J => decide ((∑ i,mag (fixedIvl (A.2 i))*radius B i) < fixedVal J.1.1)

theorem certifiedFixed_sound {a : Expr ι} {B : Box ι} {x : ι→ℚ}
    (h : certifiedFixed a B=true) (hx : B.Contains x) : 0 < a.eval x := by
  unfold certifiedFixed at h
  split at h
  · contradiction
  rename_i A hA
  have H := Expr.fixedJet_sound B a hA
  split at h
  · rename_i hpos
    exact (div_pos (by exact_mod_cast hpos) precision_pos).trans_le (H.1 x hx).1
  split at h
  · contradiction
  rename_i J hJ
  have JM := Expr.fixedJet_sound (centerBox B) a hJ
  have HM : (centerBox B).Contains (midpoint B) := fun i=>mem_point _
  have CL := (JM.1 _ HM).1
  have ER := (abs_le.mp (Expr.centered_error H hx)).1
  have EP := of_decide_eq_true h
  change fixedVal J.1.1 ≤ a.eval (midpoint B) at CL
  linarith only [CL,ER,EP]

#print axioms certifiedFixed_sound
end HTTrees.SpectralCert
