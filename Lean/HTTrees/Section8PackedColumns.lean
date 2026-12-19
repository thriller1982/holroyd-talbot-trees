module

public import HTTrees.Section8BitPack
public import HTTrees.Section8ConvexHull

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

theorem gridEval_analyticGrid_raw (b h k : ℕ) (u v w t : ℚ) :
    gridEval k u v w t (analyticGrid b h k) =
      ∏ j ∈ Finset.range k,
        ((factor b h j 0 0 : ℚ)*u*w+(factor b h j 0 1 : ℚ)*u*t+
        (factor b h j 1 0 : ℚ)*v*w+(factor b h j 1 1 : ℚ)*v*t) := by
  induction k with
  | zero => simp [gridEval,homogeneousSum,homogeneousWeight,analyticGrid]
  | succ k ih =>
    rw [analyticGrid,gridEval_linear,ih,Finset.prod_range_succ]
    ring

/-- All 256 coefficients are evaluated via one radix substitution. -/
def encodedMoment (bits b h : ℕ) : Int :=
  ∏ j ∈ Finset.range 15,
    (factor b h j 0 0 + factor b h j 0 1*2^bits +
      factor b h j 1 0*2^(bits*16)+factor b h j 1 1*2^(bits*17))

theorem encodedMoment_grid (bits b h : ℕ) :
    (encodedMoment bits b h : ℚ) =
      gridEval 15 1 (2^(bits*16)) 1 (2^bits) (analyticGrid b h 15) := by
  rw [gridEval_analyticGrid_raw]
  unfold encodedMoment
  push_cast
  apply Finset.prod_congr rfl
  intro j hj
  rw [show bits*17=bits*16+bits by ring, pow_add]
  ring

theorem gridEval_chartEntry (bits b h : ℕ) :
    gridEval 15 1 (2^(bits*16)) 1 (2^bits) (analyticGrid b h 15) =
      ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16,
        (chartEntry b i j h : ℚ)*2^(bits*(16*i+j)) := by
  unfold gridEval homogeneousSum homogeneousWeight
  simp only [one_pow,one_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have E := momentGridPrefix_agrees b h 15 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  change (chartEntry b i j h : ℚ) = _ at E
  rw [← E,show bits*(16*i+j)=(bits*16)*i+bits*j by ring,pow_add, ← pow_mul, ← pow_mul]
  ring

theorem sum_flatten_16 {R : Type*} [AddCommMonoid R] (f : ℕ→R) :
    ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, f (16*i+j) =
      ∑ i ∈ Finset.range 256, f i := by
  have E := (finProdFinEquiv : Fin 16 × Fin 16 ≃ Fin (16*16)).sum_comp
    (fun a : Fin (16*16) => f a.val)
  rw [Fintype.sum_prod_type] at E
  change (∑ i : Fin 16, ∑ j : Fin 16, f (j.val+16*i.val)) =
    (∑ i : Fin 256, f i.val) at E
  calc
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, f (16*i+j)) =
        ∑ i : Fin 16, ∑ j ∈ Finset.range 16, f (16*i.val+j) := by
      exact (Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range 16, f (16*i+j)) 16).symm
    _ = ∑ i : Fin 16, ∑ j : Fin 16, f (j.val+16*i.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Fin.sum_univ_eq_sum_range (fun j => f (16*i.val+j)) 16]
      simp only [add_comm]
    _ = _ := E.trans (Fin.sum_univ_eq_sum_range _ _)

theorem encodedMoment_packInt (bits b h : ℕ) :
    encodedMoment bits b h = packInt bits 256 (fun i => (momentGrid b h)[i]?.getD 0) := by
  have E := (encodedMoment_grid bits b h).trans (gridEval_chartEntry bits b h)
  simp only [chartEntry] at E
  rw [sum_flatten_16 (fun i => ((momentGrid b h)[i]?.getD 0 : ℚ)*2^(bits*i))] at E
  unfold packInt
  exact_mod_cast E

#print axioms encodedMoment_packInt

end HTTrees.Section8
