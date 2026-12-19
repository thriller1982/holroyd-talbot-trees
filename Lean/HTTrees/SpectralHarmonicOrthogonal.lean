module

public import HTTrees.SpectralHarmonicDecomposition
public import HTTrees.SpectralJohnsonOperator
public import HTTrees.SpectralDisjointAdjoint

@[expose] public section

namespace HTTrees

open scoped BigOperators RealInnerProductSpace
variable {V : Type*} [DecidableEq V]

noncomputable def harmonicVec (U : Finset V) (k i : ℕ) (f : Finset V→ℝ) : SliceSpace U k :=
  WithLp.toLp 2 fun A => liftSlice i f A.val

theorem sliceUp_harmonicVec (U : Finset V) (k i : ℕ) (f : Finset V→ℝ) :
    sliceUp U k (harmonicVec U k i f) = (↑(k+1-i):ℝ) • harmonicVec U (k+1) i f := by
  ext A
  have E := (Finset.mem_powersetCard.mp A.property)
  rw [sliceUp_eq_erase_sum]
  change (∑ z∈A.val, extendSlice (harmonicVec U k i f) (A.val.erase z))=_
  have S (z : V) (hz : z∈A.val) : A.val.erase z ∈ U.powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans E.1,by
      rw [Finset.card_erase_of_mem hz,E.2]; omega⟩
  have H (z : V) (hz : z∈A.val) : extendSlice (harmonicVec U k i f) (A.val.erase z)=
      liftSlice i f (A.val.erase z) := by
    exact extendSlice_apply (harmonicVec U k i f) ⟨A.val.erase z,S z hz⟩
  rw [Finset.sum_congr rfl H,sliceLift_erase_sum,E.2]
  rfl

theorem sliceDown_harmonicVec (U : Finset V) (k i : ℕ) (f : Finset V→ℝ) (hf : SliceHarmonic U i f) :
    sliceDown U k (harmonicVec U (k+1) i f) =
      (((U.card-k:ℕ):ℝ)-(i:ℝ)) • harmonicVec U k i f := by
  ext A
  let B := A.val
  have E : B⊆U ∧ B.card=k := Finset.mem_powersetCard.mp A.property
  change (∑ T : ↥(U.powersetCard (k+1)), if B⊆T.val then liftSlice i f T.val else 0) =
    (((U.card-k:ℕ):ℝ)-(i:ℝ))*liftSlice i f B
  rw [Finset.sum_coe_sort (U.powersetCard (k+1)) (fun T => if B⊆T then liftSlice i f T else 0)]
  have Q := upperSliceSum_succ_insert E.1 (liftSlice i f)
  rw [E.2] at Q
  change upperSliceSum U (k+1) (liftSlice i f) B=_
  rw [Q]
  cases i with
  | zero =>
    simp [liftSlice,Finset.card_sdiff_of_subset E.1,E.2,nsmul_eq_mul]
  | succ i =>
    have H (z : V) (hz : z∈U \ B) :=
      sliceLift_insert_succ (Finset.mem_sdiff.mp hz).2 i f
    rw [Finset.sum_congr rfl H,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_sdiff_of_subset E.1,E.2,harmonic_entering_sum E.1 hf]
    ring

theorem harmonicVec_inner_zero (U : Finset V) (k i j : ℕ) (hij : i<j)
    (f g : Finset V→ℝ) (hg : SliceHarmonic U j g) :
    ⟪harmonicVec U k i f, harmonicVec U k j g⟫ = 0 := by
  induction k with
  | zero =>
    have Z : harmonicVec U 0 j g=0 := by
      ext A
      change liftSlice j g A.val=0
      have E := (Finset.mem_powersetCard.mp A.property).2
      have H : A.val.powersetCard j=∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      simp [liftSlice,H]
    rw [Z,inner_zero_right]
  | succ k ih =>
    by_cases h : i<k+1
    · have R := LinearMap.adjoint_inner_left (sliceDown U k)
        (harmonicVec U (k+1) j g) (harmonicVec U k i f)
      rw [← sliceUp_eq_adjoint,sliceUp_harmonicVec,sliceDown_harmonicVec U k j g hg,
        real_inner_smul_left,real_inner_smul_right,ih,mul_zero] at R
      exact (mul_eq_zero.mp R).resolve_left (by exact_mod_cast (show k+1-i≠0 by omega))
    · have Z : harmonicVec U (k+1) j g=0 := by
        ext A
        change liftSlice j g A.val=0
        have E := (Finset.mem_powersetCard.mp A.property).2
        have H : A.val.powersetCard j=∅ := Finset.powersetCard_eq_empty.mpr (by omega)
        simp [liftSlice,H]
      rw [Z,inner_zero_right]

/-- Distinct lifted harmonics are orthogonal in the uniform slice inner product. -/
theorem liftSlice_dot_orthogonal (U : Finset V) (k i j : ℕ) (hij : i ≠ j)
    (f g : Finset V→ℝ) (hf : SliceHarmonic U i f) (hg : SliceHarmonic U j g) :
    sliceDot U k (liftSlice i f) (liftSlice j g)=0 := by
  have Z : ⟪harmonicVec U k i f, harmonicVec U k j g⟫=0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact harmonicVec_inner_zero U k i j h f g hg
    · rw [real_inner_comm]
      exact harmonicVec_inner_zero U k j i h g f hf
  simp only [PiLp.inner_apply, RCLike.inner_apply,conj_trivial] at Z
  change (∑ A : ↥(U.powersetCard k), liftSlice j g A.val * liftSlice i f A.val)=0 at Z
  rw [Finset.sum_coe_sort (U.powersetCard k) (fun A => liftSlice j g A * liftSlice i f A)] at Z
  unfold sliceDot
  simp only [mul_comm (liftSlice i f _),Z,zero_div]

#print axioms liftSlice_dot_orthogonal
end HTTrees
