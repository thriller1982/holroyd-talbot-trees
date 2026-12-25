module

public import HTTrees.SpectralFixedReciprocal
public import HTTrees.SpectralFixedJet

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

namespace Expr

variable {ι : Type*} [DecidableEq ι]

def fixedJetInt (B : Box ι) : Expr ι → Option (FixedJet ι)
  | .con q => some (fixedOut (point q),fun _=>(0,0))
  | .var i => some (fixedOut (B i),fun j=>if i=j then (precision,precision) else (0,0))
  | .add a b => do
    let A ← fixedJetInt B a
    let D ← fixedJetInt B b
    pure (fixedAdd A.1 D.1,fun j=>fixedAdd (A.2 j) (D.2 j))
  | .mul a b => do
    let A ← fixedJetInt B a
    let D ← fixedJetInt B b
    pure (fixedMul A.1 D.1,fun j=>fixedAdd (fixedMul (A.2 j) D.1) (fixedMul A.1 (D.2 j)))
  | .neg a => do
    let A ← fixedJetInt B a
    pure (fixedNeg A.1,fun j=>fixedNeg (A.2 j))
  | .inv a => do
    let A ← fixedJetInt B a
    if fixedSign A.1 then
      pure (inverseColumns A.1,fun j=>fixedNeg (fixedMul (A.2 j) (fixedMul (inverseColumns A.1) (inverseColumns A.1))))
    else none
  | .pos a => do
    let A ← fixedJetInt B a
    pure (fixedHinge A.1,fun j=>fixedMul (fixedSlope A.1) (A.2 j))

theorem fixedJetInt_eq (B : Box ι) (a : Expr ι) : fixedJetInt B a = fixedJet B a := by
  induction a <;> simp_all [fixedJetInt,fixedJet,inverseColumns_eq]

#print axioms fixedJetInt_eq
end Expr
end HTTrees.SpectralCert
