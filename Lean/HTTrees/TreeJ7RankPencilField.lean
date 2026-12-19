module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace HTTrees.Exterior

open scoped Polynomial

/-- Along a rational pencil, rank can drop below the rank at zero
only at a finite set. This allows perturbing to meet the protected
minor and support conditions without losing the target rank. -/
theorem rank_pencil_field_finite_exceptions {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N] (f g : M→ₗ[K]N) :
    ∃ B : Finset K, ∀ t∉B, Module.finrank K (LinearMap.range f)≤
      Module.finrank K (LinearMap.range (f+t • g)) := by
  classical
  let R := LinearMap.range f
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let g' : R→ₗ[K]R := p.comp (g.comp s)
  let B := Module.finBasis K R
  let A := LinearMap.toMatrix B B g'
  let H : Matrix (Fin (Module.finrank K R)) (Fin (Module.finrank K R)) K[X] :=
    fun i j=>Polynomial.C ((1 : Matrix _ _ K) i j)+Polynomial.X*Polynomial.C (A i j)
  let h := H.det
  have E (t : K) : h.eval t=LinearMap.det (LinearMap.id+t • g') := by
    change Polynomial.eval t H.det=_
    rw [eval_det,matPolyEquiv_eval_eq_map,← LinearMap.det_toMatrix B]
    congr 1
    ext i j
    change Polynomial.eval t (H i j)=_
    simp [H,A,Matrix.add_apply]; exact mul_comm _ _
  have h0 : h≠0 := by
    intro hz
    have H := E 0
    rw [hz,Polynomial.eval_zero,zero_smul,add_zero,LinearMap.det_id] at H
    exact zero_ne_one H
  refine ⟨h.roots.toFinset,?_⟩
  intro t ht
  have hnt : h.eval t≠0 := fun htz =>
    ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h0).mpr htz))
  have D : LinearMap.det (LinearMap.id+t • g')≠0 := (E t) ▸ hnt
  let E' : R→ₗ[K]R := LinearMap.id+t • g'
  have inj : Function.Injective E' := LinearMap.ker_eq_bot.mp (not_ne_iff.mp (fun h => D (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)))
  let F := (f+t • g).rangeRestrict.comp s
  have HC (z : R) : p ((F z : LinearMap.range (f+t • g)) : N)=E' z := by
    have hs' (z : R) : f (s z)=(z:N) := congrArg Subtype.val (LinearMap.congr_fun hs z)
    have hp' (z : R) : p (z:N)=z := LinearMap.congr_fun hp z
    simp [F,g',E',LinearMap.add_apply,hs',hp']
  have iF : Function.Injective F := by
    intro u v E
    apply inj
    rw [← HC,← HC,E]
  exact LinearMap.finrank_le_finrank_of_injective iF

#print axioms rank_pencil_field_finite_exceptions

end HTTrees.Exterior
