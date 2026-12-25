module

public import HTTrees.Exterior
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

theorem position_erase_of_lt {s : Finset V} {x y : V} (hx : x ∈ s) (hxy : x < y) :
    position (s.erase x) y + 1 = position s y := by
  unfold position
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx,hxy⟩)

theorem position_erase_of_not_lt {s : Finset V} {x y : V} (hxy : ¬ x < y) :
    position (s.erase x) y = position s y := by
  unfold position
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun h => hxy (Finset.mem_filter.mp h).2

private def signed (a : V → K) (s : Finset V) (x : V) : K :=
  (-1) ^ position s x * a x

private theorem signed_mul_flip (a b : V → K) {s : Finset V} {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    signed a s x * signed b (s.erase x) y =
      -(signed b s y * signed a (s.erase y) x) := by
  unfold signed
  rcases lt_or_gt_of_ne hxy with hl | hr
  · have hpos := position_erase_of_lt hx hl
    have hpos' := position_erase_of_not_lt (not_lt_of_ge hl.le) (s := s)
    rw [hpos', ← hpos, pow_succ]
    ring
  · have hpos := position_erase_of_lt hy hr
    have hpos' := position_erase_of_not_lt (not_lt_of_ge hr.le) (s := s)
    rw [hpos', ← hpos, pow_succ]
    ring

private theorem contraction_twice_basis (a b : V → K) (s : Finset V) :
    contraction b (contraction a (faceBasis s)) =
      ∑ x ∈ s, ∑ y ∈ s.erase x,
        (signed a s x * signed b (s.erase x) y) • faceBasis ((s.erase x).erase y) := by
  simp only [contraction_basis, map_sum, map_smul, Finset.smul_sum, smul_smul, signed]

/-- Covector contractions anticommute. -/
theorem contraction_anticomm (a b : V → K) :
    (contraction b).comp (contraction a) = -((contraction a).comp (contraction b)) := by
  apply (faceBasis (K := K) (V := V)).ext
  intro s
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, contraction_twice_basis]
  calc
    _ = ∑ y ∈ s, ∑ x ∈ s.erase y,
        (signed a s x * signed b (s.erase x) y) • faceBasis ((s.erase x).erase y) := by
      apply Finset.sum_comm'
      intro x y
      simp only [Finset.mem_erase]
      tauto
    _ = - (∑ y ∈ s, ∑ x ∈ s.erase y,
        (signed b s y * signed a (s.erase y) x) • faceBasis ((s.erase y).erase x)) := by
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro x hx
      rw [signed_mul_flip a b (Finset.mem_of_mem_erase hx) hy (Finset.ne_of_mem_erase hx),
        neg_smul, Finset.erase_right_comm]

theorem contraction_sq_eq_zero {L : Type*} [Field L] [CharZero L] (a : V → L)
    (x : E L V) : contraction a (contraction a x) = 0 := by
  have h := DFunLike.congr_fun (contraction_anticomm a a) x
  change contraction a (contraction a x) = - contraction a (contraction a x) at h
  let y := contraction a (contraction a x)
  have he : (2 : L) • y = 0 := by
    calc
      (2 : L) • y = y + y := two_smul L y
      _ = -y + y := congrArg (· + y) h
      _ = 0 := neg_add_cancel y
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

#print axioms contraction_anticomm
#print axioms contraction_sq_eq_zero

end HTTrees.Exterior
