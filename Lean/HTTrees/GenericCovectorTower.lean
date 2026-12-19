module

public import HTTrees.ContractionDepthTower
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal Exterior

universe u

variable {V : Type u}

/-- One algebraically closed field with disjoint generic blocks for
all successive contractions. -/
abbrev CovectorField (V : Type u) :=
  AlgebraicClosure (FractionRing (MvPolynomial (ℕ × V) ℚ))

noncomputable def covectorVariable (p : ℕ × V) : CovectorField V :=
  algebraMap (FractionRing (MvPolynomial (ℕ × V) ℚ)) _
    (algebraMap (MvPolynomial (ℕ × V) ℚ) _ (MvPolynomial.X p))

theorem covectorVariable_independent :
    AlgebraicIndependent ℚ (covectorVariable (V:=V)) := by
  let R := MvPolynomial (ℕ × V) ℚ
  let K := FractionRing R
  let L := CovectorField V
  have H := MvPolynomial.algebraicIndependent_X (ℕ × V) ℚ
  exact (H.map' (f:=IsScalarTower.toAlgHom ℚ R K) (IsFractionRing.injective R K)).map'
    (f:=IsScalarTower.toAlgHom ℚ K L) (algebraMap K L).injective

noncomputable def covectorGround (V : Type u) (n : ℕ) : IntermediateField ℚ (CovectorField V) :=
  IntermediateField.adjoin ℚ (covectorVariable '' {p : ℕ × V | p.1 < n})

theorem covectorGround_mono (V : Type u) : Monotone (covectorGround V) := by
  intro i j hij
  apply IntermediateField.adjoin.mono ℚ _
  exact Set.image_mono (fun p hp => lt_of_lt_of_le hp hij)

noncomputable def covectorBlock (n : ℕ) (v : V) : covectorGround V (n+1) :=
  ⟨covectorVariable (n,v),IntermediateField.subset_adjoin _ _ ⟨(n,v),Nat.lt_succ_self _,rfl⟩⟩

theorem covectorBlock_independent (n : ℕ) :
    AlgebraicIndependent (covectorGround V n) (fun v : V => covectorVariable (n,v)) := by
  have hdis : Disjoint ({p : ℕ × V | p.1 < n} : Set (ℕ × V)) {p | p.1 = n} := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    exact (Nat.ne_of_lt hp) hq
  have H := covectorVariable_independent.adjoin_of_disjoint hdis
  let e (v : V) : {p : ℕ × V | p.1 = n} := ⟨(n,v),rfl⟩
  have he : Function.Injective e := fun a b h => congrArg (fun p : {p : ℕ × V | p.1 = n} => p.val.2) h
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr (H.comp e he)

theorem covectorBlock_restrict_independent [DecidableEq V] (A : Finset V) (n : ℕ) :
    AlgebraicIndependent (covectorGround V n)
      (fun v : (A : Set V) => covectorVariable (V:=V) (n,v.val)) :=
  (covectorBlock_independent n).comp Subtype.val Subtype.val_injective

#print axioms covectorBlock_restrict_independent

end HTTrees.ExactCover
