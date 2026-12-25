module

public import HTTrees.ExteriorSigns

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

noncomputable def insertOperator (K : Type*) [CommRing K] (x : V) : E K V →ₗ[K] E K V :=
  faceBasis.constr K (fun s =>
    if x ∈ s then 0 else ((-1 : K) ^ position s x) • faceBasis (insert x s))

@[simp] theorem insertOperator_basis (x : V) (s : Finset V) :
    insertOperator K x (faceBasis s) =
      if x ∈ s then 0 else ((-1 : K) ^ position s x) • faceBasis (insert x s) := by
  unfold insertOperator
  rw [Module.Basis.constr_basis]

private theorem position_insert_of_lt {s : Finset V} {x y : V}
    (hx : x ∉ s) (hxy : x < y) : position (insert x s) y = position s y + 1 := by
  rw [← position_erase_of_lt (Finset.mem_insert_self x s) hxy, Finset.erase_insert hx]

private theorem position_insert_of_not_lt {s : Finset V} {x y : V}
    (hx : x ∉ s) (hxy : ¬ x < y) : position (insert x s) y = position s y := by
  rw [← position_erase_of_not_lt hxy (s := insert x s), Finset.erase_insert hx]

private theorem neg_pow_mul_self (n : ℕ) : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
  rw [← mul_pow]
  simp

private theorem atomic_sign_cancel (a : V → K) {s : Finset V} {x y : V}
    (hx : x ∉ s) (hy : y ∈ s) :
    (-1 : K) ^ position s x * ((-1) ^ position (insert x s) y * a y) +
      ((-1) ^ position s y * a y) * (-1) ^ position (s.erase y) x = 0 := by
  have hn : x ≠ y := fun e => hx (e ▸ hy)
  rcases lt_or_gt_of_ne hn with hl | hr
  · rw [position_insert_of_lt hx hl,
      position_erase_of_not_lt (not_lt_of_ge hl.le), pow_succ]
    ring
  · rw [position_insert_of_not_lt hx (not_lt_of_ge hr.le),
      ← position_erase_of_lt hy hr, pow_succ]
    ring

private theorem contraction_insert_basis (a : V → K) (x : V) (s : Finset V) :
    contraction a (insertOperator K x (faceBasis s)) +
      insertOperator K x (contraction a (faceBasis s)) =
      a x • faceBasis s := by
  classical
  by_cases hx : x ∈ s
  · rw [insertOperator_basis, ite_eq_left hx, map_zero, zero_add, contraction_basis, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single x]
    · rw [insertOperator_basis, ite_eq_right (Finset.notMem_erase x s), smul_smul,
        Finset.insert_erase hx, position_erase_of_not_lt (lt_irrefl x)]
      rw [mul_comm ((-1 : K) ^ position s x) (a x), mul_assoc, neg_pow_mul_self, mul_one]
    · intro y hy hn
      rw [insertOperator_basis, ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hn, hx⟩), smul_zero]
    · exact fun hn => False.elim (hn hx)
  · rw [insertOperator_basis, ite_eq_right hx, map_smul, contraction_basis, contraction_basis, map_sum,
      Finset.sum_insert hx, smul_add, smul_smul, Finset.erase_insert hx,
      position_insert_of_not_lt hx (lt_irrefl x)]
    have main : (-1 : K) ^ position s x * ((-1) ^ position s x * a x) = a x := by
      rw [← mul_assoc, neg_pow_mul_self, one_mul]
    rw [main, Finset.smul_sum, add_assoc]
    simp only [map_smul, smul_smul]
    rw [← Finset.sum_add_distrib]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro y hy
    have hn : x ≠ y := fun e => hx (e ▸ hy)
    have hxe : x ∉ s.erase y := fun h => hx (Finset.mem_of_mem_erase h)
    rw [insertOperator_basis, ite_eq_right hxe, smul_smul, Finset.erase_insert_of_ne hn,
      ← add_smul, atomic_sign_cancel a hx hy, zero_smul]

/-- Covector contraction and signed insertion satisfy the homotopy identity
on the entire exterior space. -/
theorem contraction_insert (a : V → K) (x : V) (w : E K V) :
    contraction a (insertOperator K x w) + insertOperator K x (contraction a w) =
      a x • w := by
  have h : (contraction a).comp (insertOperator K x) +
      (insertOperator K x).comp (contraction a) = a x • LinearMap.id := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    exact contraction_insert_basis a x s
  exact DFunLike.congr_fun h w

/-- At an isolated vertex, inserting it preserves the face span. -/
theorem insertOperator_mem_of_isolated (G : SimpleGraph V) (D : Finset V) {x : V}
    (hx : x ∈ D) (hi : ∀ y ∈ D, ¬ G.Adj x y)
    {w : E K V} (hw : w ∈ faceSpan (independentFaces G D)) :
    insertOperator K x w ∈ faceSpan (independentFaces G D) := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [insertOperator_basis]
    split
    · exact Submodule.zero_mem _
    · obtain ⟨hsub, hInd⟩ := mem_independentFaces.mp hs
      exact Submodule.smul_mem _ _ (basis_mem_faceSpan (mem_independentFaces.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx,hsub⟩,
          independent_insert_iff.mpr ⟨hInd, fun y hy => hi y (hsub hy)⟩⟩))
  | zero => simp
  | add z y _ _ hz hy => exact map_add (insertOperator K x) z y ▸ Submodule.add_mem _ hz hy
  | smul r z _ hz => exact map_smul (insertOperator K x) r z ▸ Submodule.smul_mem _ r hz

/-- A nonzero covector coordinate at an isolated vertex makes every cycle
of the independence span a boundary. -/
theorem contraction_exact_of_isolated {L : Type*} [Field L]
    (G : SimpleGraph V) (D : Finset V) {x : V} (hx : x ∈ D)
    (hi : ∀ y ∈ D, ¬ G.Adj x y) (a : V → L) (ha : a x ≠ 0)
    {w : E L V} (hw : w ∈ faceSpan (independentFaces G D)) (hz : contraction a w = 0) :
    ∃ z ∈ faceSpan (independentFaces G D), contraction a z = w := by
  refine ⟨(a x)⁻¹ • insertOperator L x w,
    Submodule.smul_mem _ _ (insertOperator_mem_of_isolated G D hx hi hw), ?_⟩
  have h := contraction_insert a x w
  rw [hz, map_zero, add_zero] at h
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]

#print axioms contraction_insert
#print axioms contraction_exact_of_isolated

end HTTrees.Exterior
