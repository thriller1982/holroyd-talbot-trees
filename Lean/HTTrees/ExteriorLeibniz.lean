module

public import HTTrees.ExteriorDegrees
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace HTTrees.Exterior

variable {K V : Type*} [CommRing K] [LinearOrder V]

noncomputable def generator (K : Type*) [CommRing K] (v : V) : E K V :=
  ExteriorAlgebra.ι K (Finsupp.single v 1)

theorem faceBasis_eq_prod (s : Finset V) :
    faceBasis (K := K) s = (s.sort.map (generator K)).prod := by
  let bs : Module.Basis V K (VertexSpace K V) := Finsupp.basisSingleOne
  change bs.ExteriorAlgebra s = _
  rw [ExteriorAlgebra.basis_apply]
  change ExteriorAlgebra.ιMulti_family K s.card bs (Set.powersetCard.ofCard (s := s) rfl) = _
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.val_ofCard, Function.comp_apply]
  change ((List.finRange s.card).map (fun i => generator K (s.orderEmbOfFin rfl i))).prod = _
  change ((List.finRange s.card).map (generator K ∘ (s.orderEmbOfFin rfl : Fin s.card → V))).prod = _
  rw [← List.map_map, Finset.listMap_orderEmbOfFin_finRange]

@[simp] theorem faceBasis_empty : faceBasis (K := K) (∅ : Finset V) = 1 := by
  rw [faceBasis_eq_prod]
  simp

theorem generator_mul_basis_min {x : V} {s : Finset V} (hx : x ∉ s)
    (hmin : ∀ y ∈ s, x ≤ y) :
    generator K x * faceBasis s = faceBasis (insert x s) := by
  rw [faceBasis_eq_prod, faceBasis_eq_prod, Finset.sort_insert (· ≤ ·) hmin hx]
  rfl

omit [LinearOrder V] in
theorem generator_mul_swap (x y : V) : generator K x * generator K y =
    -(generator K y * generator K x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

omit [LinearOrder V] in
@[simp] theorem generator_square (x : V) : generator K x * generator K x = 0 :=
  ExteriorAlgebra.ι_sq_zero (R := K) _

private theorem position_eq_zero_of_le {x : V} {s : Finset V}
    (h : ∀ y ∈ s, x ≤ y) : position s x = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_false_of_mem
  intro y hy
  exact not_lt_of_ge (h y hy)

theorem generator_mul_basis (x : V) (s : Finset V) :
    generator K x * faceBasis s =
      if x ∈ s then 0 else ((-1 : K) ^ position s x) • faceBasis (insert x s) := by
  classical
  by_cases hx : x ∈ s
  · have hh : ¬ Disjoint ({x} : Finset V) s := Finset.not_disjoint_iff.mpr ⟨x,by simp,hx⟩
    have hg : generator K x = faceBasis (K := K) {x} := by rw [faceBasis_eq_prod]; simp
    rw [hg,ite_eq_left hx]
    exact basis_mul_eq_zero hh
  rw [ite_eq_right hx]
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hmin : ∀ y ∈ s, x ≤ y
    · rw [generator_mul_basis_min hx hmin, position_eq_zero_of_le hmin, pow_zero, one_smul]
    · push Not at hmin
      obtain ⟨z,hz,hzx⟩ := hmin
      have hn : s.Nonempty := ⟨z,hz⟩
      let m := s.min' hn
      let t := s.erase m
      have hm : m ∈ s := Finset.min'_mem _ _
      have hmt : m ∉ t := Finset.notMem_erase _ _
      have hx' : x ∉ t := fun h => hx (Finset.mem_of_mem_erase h)
      have hlt : m < x := lt_of_le_of_lt (Finset.min'_le s z hz) hzx
      have htle (y : V) (hy : y ∈ t) : m ≤ y := Finset.min'_le s y (Finset.mem_of_mem_erase hy)
      have has : insert m t = s := Finset.insert_erase hm
      have hp : position t x + 1 = position s x := position_erase_of_lt hm hlt
      have hm' : m ∉ insert x t := by simp [hlt.ne,hmt]
      have hst : insert m (insert x t) = insert x s := by rw [Finset.insert_comm,has]
      have hle (y : V) (hy : y ∈ insert x t) : m ≤ y := by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hlt.le
        · exact htle y hy
      calc
        _ = generator K x * (generator K m * faceBasis t) := by rw [generator_mul_basis_min hmt htle,has]
        _ = -(generator K m * (generator K x * faceBasis t)) := by
          rw [← mul_assoc, generator_mul_swap x m, neg_mul, mul_assoc]
        _ = -(((-1 : K) ^ position t x) • faceBasis (insert x s)) := by
          rw [ih t (Finset.erase_ssubset hm) hx', mul_smul_comm,
            generator_mul_basis_min hm' hle,hst]
        _ = _ := by rw [← hp, pow_succ, mul_neg_one, neg_smul]

theorem insertOperator_eq_generator_mul (x : V) (w : E K V) :
    insertOperator K x w = generator K x * w := by
  have H : insertOperator K x = LinearMap.mulLeft K (generator K x) := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    rw [insertOperator_basis]
    exact (generator_mul_basis x s).symm
  exact DFunLike.congr_fun H w

theorem contraction_mul_generator (a : V → K) (x : V) (w : E K V) :
    contraction a (generator K x * w) =
      a x • w - generator K x * contraction a w := by
  have H := contraction_insert a x w
  rw [insertOperator_eq_generator_mul,insertOperator_eq_generator_mul] at H
  exact eq_sub_of_add_eq H

theorem contraction_mul_faceBasis (a : V → K) (s : Finset V) (w : E K V) :
    contraction a (faceBasis s * w) =
      contraction a (faceBasis s) * w +
        ((-1 : K) ^ s.card) • (faceBasis s * contraction a w) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hn : s.Nonempty
    · let m := s.min' hn
      let t := s.erase m
      have hm : m ∈ s := Finset.min'_mem _ _
      have hmt : m ∉ t := Finset.notMem_erase _ _
      have has : insert m t = s := Finset.insert_erase hm
      have hb : generator K m * faceBasis t = faceBasis s :=
        (generator_mul_basis_min hmt (fun y hy => Finset.min'_le s y (Finset.mem_of_mem_erase hy))).trans
          (congrArg (faceBasis (K := K)) has)
      have hc : s.card = t.card + 1 := (Finset.card_erase_add_one hm).symm
      rw [← hb, hc, mul_assoc, contraction_mul_generator, contraction_mul_generator,
        ih t (Finset.erase_ssubset hm), pow_succ, mul_neg_one, neg_smul]
      simp only [mul_add,mul_smul_comm,smul_mul_assoc,sub_mul,mul_assoc]
      abel
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
      have hzero : contraction a (faceBasis (∅ : Finset V)) = 0 := by simp only [contraction_basis, Finset.sum_empty]
      rw [hzero,faceBasis_empty]
      simp

/-- The graded product rule for contraction on any homogeneous left factor. -/
theorem contraction_mul_homogeneous (a : V → K) (F : Finset (Finset V)) (r : ℕ)
    (hF : ∀ s ∈ F, s.card = r) {u : E K V} (hu : u ∈ faceSpan F) (w : E K V) :
    contraction a (u*w) =
      contraction a u * w + ((-1 : K)^r) • (u * contraction a w) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    simpa only [hF s hs] using contraction_mul_faceBasis a s w
  | zero => simp
  | add z y _ _ hz hy =>
    simp only [add_mul,map_add,smul_add,hz,hy]
    abel
  | smul c z _ hz =>
    simp only [smul_mul_assoc,map_smul,hz,smul_add,smul_smul]
    rw [mul_comm c]

#print axioms contraction_mul_homogeneous

end HTTrees.Exterior
