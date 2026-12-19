module

public import HTTrees.ExteriorBaseChange
public import HTTrees.ExteriorNaturality

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K Q V : Type*} [Field K] [Field Q] [Algebra K Q] [LinearOrder V]

theorem contraction_scalarEmbed_basis (a : V → K) (s : Finset V) :
    contraction (fun v => algebraMap K Q (a v)) (exteriorScalarEmbed (faceBasis (K := K) s)) =
      exteriorScalarEmbed (contraction a (faceBasis s)) := by
  rw [exteriorScalarEmbed_basis,contraction_basis,contraction_basis,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_smulₛₗ,exteriorScalarEmbed_basis]
  change ((-1 : Q) ^ position s v * algebraMap K Q (a v)) • faceBasis (s.erase v) =
    (algebraMap K Q ((-1 : K) ^ position s v * a v)) • faceBasis (s.erase v)
  rw [map_mul,map_pow,map_neg,map_one]

theorem contraction_scalarEmbed (a : V → K) (u : E K V) :
    contraction (fun v => algebraMap K Q (a v)) (exteriorScalarEmbed u) =
      exteriorScalarEmbed (contraction a u) := by
  let f := contraction (fun v => algebraMap K Q (a v))
  have H : f.comp (exteriorScalarEmbed (K := K) (Q := Q) (V := V)) =
      exteriorScalarEmbed.comp (contraction a) := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    exact contraction_scalarEmbed_basis a s
  exact DFunLike.congr_fun H u

theorem coordinate_scalarEmbed (x : V) (u : E K V) :
    coordinate Q x (exteriorScalarEmbed u) = exteriorScalarEmbed (coordinate K x u) := by
  have H := contraction_scalarEmbed (Q := Q) (fun v => if v = x then 1 else 0) u
  have he : (fun v => algebraMap K Q (if v = x then 1 else 0)) = fun v => if v = x then 1 else 0 := by
    funext v
    by_cases h : v = x <;> simp [h]
  rw [he] at H
  exact H

#print axioms coordinate_scalarEmbed

end HTTrees.Exterior
