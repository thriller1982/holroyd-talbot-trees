module

public import HTTrees.SpectralJohnsonCounting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace HTTrees

open scoped BigOperators RealInnerProductSpace
variable {V : Type*} [DecidableEq V]

abbrev SliceSpace (U : Finset V) (k : ℕ) :=
  EuclideanSpace ℝ (↥(U.powersetCard k))

def sliceUp (U : Finset V) (k : ℕ) : SliceSpace U k →ₗ[ℝ] SliceSpace U (k+1) where
  toFun f := WithLp.toLp 2 fun A => ∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B else 0
  map_add' f g := by
    ext A
    change (∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B+g B else 0)=
      (∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B else 0)+
      ∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then g B else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    split <;> simp
  map_smul' c f := by
    ext A
    change (∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then c*f B else 0)=
      c * ∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    split <;> simp

def sliceDown (U : Finset V) (k : ℕ) : SliceSpace U (k+1) →ₗ[ℝ] SliceSpace U k where
  toFun f := WithLp.toLp 2 fun B => ∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then f A else 0
  map_add' f g := by
    ext B
    change (∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then f A+g A else 0)=
      (∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then f A else 0)+
      ∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then g A else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    split <;> simp
  map_smul' c f := by
    ext B
    change (∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then c*f A else 0)=
      c * ∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then f A else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    split <;> simp

theorem sliceUp_eq_adjoint (U : Finset V) (k : ℕ) :
    sliceUp U k = (sliceDown U k).adjoint := by
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ A : ↥(U.powersetCard (k+1)), g A *
      (∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B else 0)) =
    ∑ B : ↥(U.powersetCard k), (∑ A : ↥(U.powersetCard (k+1)), if B.val ⊆ A.val then g A else 0) * f B
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  split <;> simp

def extendSlice {U : Finset V} {k : ℕ} (f : SliceSpace U k) (B : Finset V) : ℝ :=
  if h : B ∈ U.powersetCard k then f ⟨B,h⟩ else 0

@[simp] theorem extendSlice_apply {U : Finset V} {k : ℕ} (f : SliceSpace U k) (B : ↥(U.powersetCard k)) :
    extendSlice f B.val = f B := by simp [extendSlice,B.property]

theorem sliceDown_harmonic {U : Finset V} {k : ℕ} {f : SliceSpace U (k+1)}
    (hf : f ∈ (sliceDown U k).ker) : SliceHarmonic U (k+1) (extendSlice f) := by
  intro B hB hcard
  have E : B ∈ U.powersetCard k := Finset.mem_powersetCard.mpr ⟨hB, by omega⟩
  have H := congrArg (fun z : SliceSpace U k => z ⟨B,E⟩) (LinearMap.mem_ker.mp hf)
  change (∑ A : ↥(U.powersetCard (k+1)), if B ⊆ A.val then f A else 0)=0 at H
  unfold upperSliceSum
  rw [← Finset.sum_coe_sort]
  simpa only [extendSlice_apply] using H

omit [DecidableEq V] in
private theorem liftSlice_at_own_level {A : Finset V} (f : Finset V → ℝ) :
    liftSlice A.card f A = f A := by simp [liftSlice]

private theorem predecessors_eq (A : Finset V) (k : ℕ) (hk : A.card=k+1) :
    A.powersetCard k=A.image (A.erase ·) := by
  ext B
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨H,h⟩
    have Hc := Finset.card_sdiff_of_subset H
    rw [hk,h,show k+1-k=1 by omega] at Hc
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp Hc
    have hz' := (Finset.mem_sdiff.mp (show z∈A \ B by simp [hz]))
    refine ⟨z,hz'.1,?_⟩
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hne,hxA⟩
      by_contra hb
      have hh : x∈A \ B := Finset.mem_sdiff.mpr ⟨hxA,hb⟩
      exact hne (by simpa [hz] using hh)
    · exact fun hb=>⟨fun e=>hz'.2 (e ▸ hb),H hb⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hz,hk]; omega⟩

theorem sliceUp_eq_erase_sum {U : Finset V} {k : ℕ} (f : SliceSpace U k)
    (A : ↥(U.powersetCard (k+1))) :
    sliceUp U k f A = ∑ z∈A.val, extendSlice f (A.val.erase z) := by
  obtain ⟨hU,hcard⟩ := Finset.mem_powersetCard.mp A.property
  change (∑ B : ↥(U.powersetCard k), if B.val ⊆ A.val then f B else 0)=_
  have E : (U.powersetCard k).filter (·⊆A.val)=A.val.powersetCard k := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans hU,h.2⟩,h.1⟩⟩
  conv_lhs => arg 2; ext B; rw [← extendSlice_apply f B]
  rw [Finset.sum_coe_sort (U.powersetCard k) (fun B => if B ⊆ A.val then extendSlice f B else 0), ← Finset.sum_filter,E,predecessors_eq _ _ hcard,Finset.sum_image]
  intro z hz x hx He
  by_contra H
  change A.val.erase z = A.val.erase x at He
  exact Finset.notMem_erase z A.val (He.symm ▸ Finset.mem_erase.mpr ⟨H,hz⟩)

/-- Harmonic lifts span every slice. No assertion that the modes are nonzero is needed. -/
theorem slice_harmonics_span (U : Finset V) (k : ℕ) (f : SliceSpace U k) :
    ∃ h : ℕ → Finset V → ℝ, (∀ i ≤ k, SliceHarmonic U i (h i)) ∧
      ∀ A : ↥(U.powersetCard k), f A = ∑ i ∈ Finset.range (k+1), liftSlice i (h i) A.val := by
  induction k with
  | zero =>
    refine ⟨fun _ => extendSlice f, fun i hi => ?_, fun A=>?_⟩
    · obtain rfl : i=0 := by omega
      intro B _ hh
      omega
    · have hA := (Finset.mem_powersetCard.mp A.property).2
      simpa only [Nat.zero_add,Finset.sum_range_one,hA,extendSlice_apply] using
        (liftSlice_at_own_level (A:=A.val) (extendSlice f)).symm
  | succ k ih =>
    obtain ⟨y,hy,z,hz,E⟩ := (sliceDown U k).ker.exists_add_mem_mem_orthogonal f
    rw [LinearMap.orthogonal_ker, ← sliceUp_eq_adjoint] at hz
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨h,hh,Eh⟩ := ih w
    let H : ℕ → Finset V → ℝ := fun i B =>
      if i≤k then (↑(k+1-i):ℝ)*h i B else extendSlice y B
    refine ⟨H, fun i hi => ?_, fun A => ?_⟩
    · by_cases hi' : i≤k
      · intro B hB hBi
        have hZ := hh i hi' B hB hBi
        simp only [H,hi',ite_true,upperSliceSum] at hZ ⊢
        rw [← Finset.sum_filter] at hZ ⊢
        rw [← Finset.mul_sum,hZ,mul_zero]
      · obtain rfl : i=k+1 := by omega
        simpa [H,hi'] using sliceDown_harmonic hy
    · have hA := (Finset.mem_powersetCard.mp A.property).2
      have hU := (Finset.mem_powersetCard.mp A.property).1
      have EA := congrArg (fun z : SliceSpace U (k+1) => z A) E
      change f A = y A + sliceUp U k w A at EA
      rw [EA,Finset.sum_range_succ]
      change y A + sliceUp U k w A = _
      rw [sliceUp_eq_erase_sum]
      have Ey : liftSlice (k+1) (H (k+1)) A.val=y A := by
        simpa [H,show ¬ k+1≤k by omega,hA] using
          liftSlice_at_own_level (A:=A.val) (extendSlice y)
      rw [Ey,add_comm (y A)]
      congr 1
      have Er (v : V) (hv : v∈A.val) :
          extendSlice w (A.val.erase v)=∑ i∈Finset.range (k+1),liftSlice i (h i) (A.val.erase v) := by
        have e : A.val.erase v∈U.powersetCard k := Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset _ _).trans hU,by rw [Finset.card_erase_of_mem hv,hA]; omega⟩
        simpa only [extendSlice_apply w ⟨_,e⟩] using Eh ⟨_,e⟩
      rw [Finset.sum_congr rfl Er,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hie : i≤k := by have := Finset.mem_range.mp hi; omega
      rw [sliceLift_erase_sum,hA]
      unfold liftSlice
      simp only [H,hie,ite_true,← Finset.mul_sum]

#print axioms slice_harmonics_span
end HTTrees
