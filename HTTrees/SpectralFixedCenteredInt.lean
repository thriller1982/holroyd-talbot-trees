module

public import HTTrees.SpectralFixedJetInt
public import HTTrees.SpectralFixedCentered

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def certifiedFixedInt (a : Expr ι) (B : Box ι) : Bool :=
  match a.fixedJetInt B with
  | none => false
  | some A =>
    if 0 < A.1.1 then true else
      match a.fixedJetInt (centerBox B) with
      | none => false
      | some J => decide ((∑ i,mag (fixedIvl (A.2 i))*radius B i) < fixedVal J.1.1)

theorem certifiedFixedInt_eq (a : Expr ι) (B : Box ι) : certifiedFixedInt a B = certifiedFixed a B := by
  simp only [certifiedFixedInt,certifiedFixed,Expr.fixedJetInt_eq]
  rfl

#print axioms certifiedFixedInt_eq
end HTTrees.SpectralCert
