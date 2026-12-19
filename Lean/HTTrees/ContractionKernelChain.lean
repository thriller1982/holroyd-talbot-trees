module

public import HTTrees.GenericCovectorTower
public import HTTrees.ContractionDimensionSeries

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal PowerSeries Exterior
open scoped PowerSeries

universe u

variable {V M : Type u} [DecidableEq V] [AddCommGroup M] [Module (CovectorField V) M]

noncomputable def GradedContractionSystem.genericKernels
    (C : GradedContractionSystem (CovectorField V) V M) : ℕ →
      GradedContractionSystem (CovectorField V) V M
  | 0 => C
  | n+1 => (C.genericKernels n).kernel (fun v => covectorVariable (n,v))

theorem GradedContractionSystem.genericKernels_depth [Module.Finite (CovectorField V) M]
    (C : GradedContractionSystem (CovectorField V) V M) (A : Finset V) {d : ℕ}
    (hd : d ≤ A.card) (hC : C.HasDepth (covectorGround V 0) A d) (n : ℕ) :
    (C.genericKernels n).HasDepth (covectorGround V n) A (d-n) := by
  induction n with
  | zero => simpa [GradedContractionSystem.genericKernels] using hC
  | succ n ih =>
    let f := IntermediateField.inclusion (covectorGround_mono V (Nat.le_succ n))
    letI : Algebra (covectorGround V n) (covectorGround V (n+1)) :=
      f.toRingHom.toAlgebra
    letI : IsScalarTower (covectorGround V n) (covectorGround V (n+1)) (CovectorField V) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have H := (C.genericKernels n).kernel_depth_of_independent (F:=covectorGround V n)
      (K:=covectorGround V (n+1)) A (show d-n ≤ A.card by omega) ih (covectorBlock n)
      (covectorBlock_restrict_independent A n)
    change ((C.genericKernels n).kernel (fun v => covectorVariable (n,v))).HasDepth (covectorGround V (n+1)) A (d-(n+1))
    rw [show d-(n+1)=d-n-1 by omega]
    exact H

theorem GradedContractionSystem.genericKernels_exact [Module.Finite (CovectorField V) M]
    (C : GradedContractionSystem (CovectorField V) V M) (A : Finset V) {d : ℕ}
    (hd : d ≤ A.card) (hC : C.HasDepth (covectorGround V 0) A d) (n j : ℕ)
    (hj : j < d-n) :
    (C.genericKernels n).Exact (fun v => covectorVariable (n,v)) j := by
  have H := C.genericKernels_depth A hd hC n
  apply H _ j hj
  have H' := trdeg_adjoin_of_independent _ (covectorBlock_restrict_independent A n)
  have he : Set.range (fun v : (A : Set V) => covectorVariable (n,v.val)) =
      (fun v : V => covectorVariable (n,v)) '' (A : Set V) := by
    ext x
    exact ⟨fun ⟨v,hv⟩ => ⟨v,v.property,hv⟩,fun ⟨v,hv,hx⟩ => ⟨⟨v,hv⟩,hx⟩⟩
  rw [← he,H']
  have hc : (#(A : Set V) : Cardinal) = (A.card : Cardinal) := by simp
  rw [hc]
  exact_mod_cast (show A.card-(d-n)+j < A.card by omega)

/-- Positivity of every low-degree normalized dimension coefficient,
using finitely many exact generic kernels in one algebraic closure. -/
theorem GradedContractionSystem.genericKernels_coeff_nonneg [Module.Finite (CovectorField V) M]
    (C : GradedContractionSystem (CovectorField V) V M) (A : Finset V) {d j : ℕ}
    (hd : d ≤ A.card) (hC : C.HasDepth (covectorGround V 0) A d)
    (hj : j ≤ d) (hj0 : 0 < j) : 0 ≤ coeff j ((1-X)^d*C.dimensionPrefix j) := by
  let n := d-j+1
  have H (k : ℕ) (hk : k ≤ n) :
      coeff j ((1-X)^d*C.dimensionPrefix j) =
        coeff j ((1-X)^(d-k)*(C.genericKernels k).dimensionPrefix j) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (by omega)]
      have hk' : d-(k+1)+1 = d-k := by dsimp [n] at hk; omega
      have K := (C.genericKernels k).coeff_dimensionPrefix_kernel
        (fun v => covectorVariable (k,v)) j (d-(k+1))
        (fun i hi => C.genericKernels_exact A hd hC k i (by dsimp [n] at hk; omega))
      rwa [hk'] at K
  rw [H n le_rfl]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  rw [show d-n=i by dsimp [n]; omega, GradedContractionSystem.coeff_dimensionPrefix_final]
  exact_mod_cast Nat.zero_le _

#print axioms GradedContractionSystem.genericKernels_coeff_nonneg

end HTTrees.ExactCover
