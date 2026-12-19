module

public import HTTrees.RelativeExact

@[expose] public section

namespace HTTrees.ExactCover

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def inside (S J : Submodule K M) : Submodule K S := J.comap S.subtype

/-- All vector-space subquotients are represented with the same model,
including subspaces not presented with an explicit quotient basis. -/
abbrev GradedPiece (S J : Submodule K M) := S ⧸ inside S J

def inducedPieceMap (b : M →ₗ[K] M) (S J T I : Submodule K M)
    (hST : ∀ x ∈ S, b x ∈ T) (hJI : ∀ x ∈ J, b x ∈ I) :
    GradedPiece S J →ₗ[K] GradedPiece T I :=
  let f := (b.domRestrict S).codRestrict T (fun x => hST x x.property)
  (inside S J).liftQ ((inside T I).mkQ.comp f) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact hJI x hx)

@[simp] theorem inducedPieceMap_mk (b : M →ₗ[K] M) (S J T I : Submodule K M)
    (hST : ∀ x ∈ S, b x ∈ T) (hJI : ∀ x ∈ J, b x ∈ I) (x : S) :
    inducedPieceMap b S J T I hST hJI ((inside S J).mkQ x) =
      (inside T I).mkQ ⟨b x,hST x x.property⟩ := rfl

/-- Exactness on the quotient is equivalent to correcting any lifted
cycle by a vector from the denominator space. -/
theorem inducedPieceMap_exact {b : M →ₗ[K] M} {S J T I U W : Submodule K M}
    (hST : ∀ x ∈ S, b x ∈ T) (hJI : ∀ x ∈ J, b x ∈ I)
    (hTU : ∀ x ∈ U, b x ∈ S) (hWJ : ∀ x ∈ W, b x ∈ J)
    (h : ∀ x ∈ S, b x ∈ I → ∃ z ∈ U, x-b z ∈ J) :
    ∀ x : GradedPiece S J, inducedPieceMap b S J T I hST hJI x = 0 →
      ∃ z : GradedPiece U W, inducedPieceMap b U W S J hTU hWJ z = x := by
  intro x hx
  obtain ⟨y,rfl⟩ := (inside S J).mkQ_surjective x
  rw [inducedPieceMap_mk] at hx
  have hy : b y ∈ I := (Submodule.Quotient.mk_eq_zero (inside T I)).mp hx
  obtain ⟨z,hz,hzy⟩ := h y y.property hy
  refine ⟨(inside U W).mkQ ⟨z,hz⟩,?_⟩
  rw [inducedPieceMap_mk]
  symm
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (inside S J)).mpr hzy

theorem inducedPieceMap_anticomm {a b : M →ₗ[K] M} (S J T I U W : Submodule K M)
    (haST : ∀ x ∈ S, a x ∈ T) (haJI : ∀ x ∈ J, a x ∈ I)
    (haTU : ∀ x ∈ T, a x ∈ U) (haIW : ∀ x ∈ I, a x ∈ W)
    (hbST : ∀ x ∈ S, b x ∈ T) (hbJI : ∀ x ∈ J, b x ∈ I)
    (hbTU : ∀ x ∈ T, b x ∈ U) (hbIW : ∀ x ∈ I, b x ∈ W)
    (hab : ∀ x, a (b x) = -b (a x)) :
    (inducedPieceMap a T I U W haTU haIW).comp (inducedPieceMap b S J T I hbST hbJI) =
      -((inducedPieceMap b T I U W hbTU hbIW).comp (inducedPieceMap a S J T I haST haJI)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (inside S J).mkQ_surjective x
  simp only [LinearMap.comp_apply,LinearMap.neg_apply,inducedPieceMap_mk,← map_neg]
  exact congrArg (inside U W).mkQ (Subtype.ext (hab y))

theorem inducedPieceMap_square_zero {b : M →ₗ[K] M} (S J T I U W : Submodule K M)
    (hST : ∀ x ∈ S, b x ∈ T) (hJI : ∀ x ∈ J, b x ∈ I)
    (hTU : ∀ x ∈ T, b x ∈ U) (hIW : ∀ x ∈ I, b x ∈ W)
    (hbb : ∀ x, b (b x) = 0) :
    (inducedPieceMap b T I U W hTU hIW).comp (inducedPieceMap b S J T I hST hJI) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (inside S J).mkQ_surjective x
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,inducedPieceMap_mk]
  rw [← map_zero (inside U W).mkQ]
  exact congrArg (inside U W).mkQ (Subtype.ext (hbb y))

#print axioms inducedPieceMap_square_zero
#print axioms inducedPieceMap_exact
#print axioms inducedPieceMap_anticomm

end HTTrees.ExactCover
