module

public import HTTrees.ExteriorAmbientSeriesCast
public import HTTrees.ExteriorBranchMeasureIdentity
public import HTTrees.QuotaAtomicMass

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

private theorem list_sum_mul_left' {R : Type*} [Semiring R] (a : R) (S : List R) :
    a*S.sum=(S.map (fun x => a*x)).sum := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.sum_cons,mul_add,ih,List.map_cons]

theorem ExteriorAmbient.forestAmbientSum_normalization_branch {G : SimpleGraph Vₙ} {H J C : Finset Vₙ}
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hL : ∀ u∈l,u∉C)
    (hJ : H \ l.toFinset=J) (hC : C⊆J) (hCI : Independent G C)
    (a : Vₙ → ℚ) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0) (m : ℕ) :
    ((ExteriorAmbient.forestImage G H a).sup (ExteriorAmbient.forestKernel G J a)).normalization (m+1) =
      (ExteriorAmbient.forestKernel G J a).normalization (m+1) +
        X*((branchDeletingDomains G H l).map (fun E => (ExteriorAmbient.forestImage G E a).normalization m)).sum := by
  have E := independent_support_ambientSum_branch_identity l hl hH hL hJ hC hCI
    (fun x => algebraMap ℚ Lₙ (a x)) (fun x hx => by simp [ha x hx])
    (fun x hx => by simpa using hn x hx)
  rw [ExteriorAmbient.forestAmbientSum_normalization,E,dimensionNormalize_add,dimensionNormalize_X_mul,
    dimensionNormalize_list_sum,← ExteriorAmbient.forestKernel_normalization]
  simp only [← ExteriorAmbient.forestImage_normalization]

theorem ExteriorAmbient.forestKernel_normalization_branch {G : SimpleGraph Vₙ} {H J C : Finset Vₙ}
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hL : ∀ u∈l,u∉C)
    (hJ : H \ l.toFinset=J) (hCI : Independent G C)
    (a : Vₙ → ℚ) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0) (m : ℕ) :
    (ExteriorAmbient.forestKernel G H a).normalization (m+1) =
      (ExteriorAmbient.forestKernel G J a).normalization (m+1) +
        X*((branchDeletingDomains G H l).map (fun E => (ExteriorAmbient.forestImage G E a).normalization m)).sum +
          dimensionNormalize (m+1) (homologySeries G H (fun x => algebraMap ℚ Lₙ (a x)) -
            homologySeries G J (fun x => algebraMap ℚ Lₙ (a x))) := by
  have E := independent_support_deletion_cycle_branch_identity l hl hH hL hJ hCI
    (fun x => algebraMap ℚ Lₙ (a x)) (fun x hx => by simp [ha x hx])
    (fun x hx => by simpa using hn x hx)
  rw [ExteriorAmbient.forestKernel_normalization G H,E,dimensionNormalize_add,dimensionNormalize_add,
    dimensionNormalize_X_mul,dimensionNormalize_list_sum,← ExteriorAmbient.forestKernel_normalization]
  simp only [← ExteriorAmbient.forestImage_normalization]

/-- At the common failure quota, normalized branch atoms keep exactly their
previous number of successes: the rank shift is absorbed by the factor X. -/
theorem structural_atomic_sum_cut {H : ℚ⟦X⟧} {ι : Type*} (l : List ι) (G : ι → ℚ⟦X⟧)
    (k b : ℕ) (s : ℚ) :
    atomicQuotaMass (H+X*(l.map G).sum) (k+1) b s =
      atomicQuotaMass H (k+1) b s + (l.map (fun i => atomicQuotaMass (G i) k b s)).sum := by
  rw [atomicQuotaMass_add,atomicQuotaMass_X_mul]
  congr 1
  induction l with
  | nil => simp [atomicQuotaMass]
  | cons i l ih => simp only [List.map_cons,List.sum_cons,atomicQuotaMass_add,ih]

theorem ExteriorAmbient.forestAmbientSum_atomic_branch {G : SimpleGraph Vₙ} {H J C : Finset Vₙ}
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hL : ∀ u∈l,u∉C)
    (hJ : H \ l.toFinset=J) (hC : C⊆J) (hCI : Independent G C)
    (a : Vₙ → ℚ) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass (((ExteriorAmbient.forestImage G H a).sup
      (ExteriorAmbient.forestKernel G J a)).normalization (k+b+1)) (k+1) b s =
      atomicQuotaMass ((ExteriorAmbient.forestKernel G J a).normalization (k+b+1)) (k+1) b s +
       ((branchDeletingDomains G H l).map (fun E =>
         atomicQuotaMass ((ExteriorAmbient.forestImage G E a).normalization (k+b)) k b s)).sum := by
  rw [ExteriorAmbient.forestAmbientSum_normalization_branch l hl hH hL hJ hC hCI a ha hn]
  exact structural_atomic_sum_cut _ _ k b s

#print axioms ExteriorAmbient.forestAmbientSum_atomic_branch
#print axioms ExteriorAmbient.forestKernel_normalization_branch

end HTTrees.Exterior
