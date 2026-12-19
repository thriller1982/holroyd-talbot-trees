module

public import HTTrees.ExteriorDegrees

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

noncomputable def coordinate (K : Type*) [CommRing K] (x : V) : E K V →ₗ[K] E K V :=
  contraction (fun y => if y = x then 1 else 0)

noncomputable def dropContaining (K : Type*) [CommRing K] (x : V) : E K V →ₗ[K] E K V :=
  faceBasis.constr K (fun s => if x ∈ s then 0 else faceBasis s)

@[simp] theorem coordinate_basis (x : V) (s : Finset V) :
    coordinate K x (faceBasis s) =
      if x ∈ s then ((-1 : K) ^ position s x) • faceBasis (s.erase x) else 0 := by
  classical
  rw [coordinate, contraction_basis]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Finset.sum_eq_single x]
    · simp
    · intro y _ h
      simp [h]
    · exact fun h => False.elim (h hx)
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro y hy
    have h : y ≠ x := fun e => hx (e ▸ hy)
    simp [h]

@[simp] theorem dropContaining_basis (x : V) (s : Finset V) :
    dropContaining K x (faceBasis s) = if x ∈ s then 0 else faceBasis s := by
  unfold dropContaining
  rw [Module.Basis.constr_basis]

theorem coordinate_insert_decompose (x : V) (w : E K V) :
    dropContaining K x w + insertOperator K x (coordinate K x w) = w := by
  have H : dropContaining K x + (insertOperator K x).comp (coordinate K x) = LinearMap.id := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      dropContaining_basis, coordinate_basis]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx, ite_eq_left hx, zero_add, map_smul, insertOperator_basis,
        ite_eq_right (Finset.notMem_erase x s), smul_smul,
        Finset.insert_erase hx, position_erase_of_not_lt (lt_irrefl x), ← mul_pow]
      simp
    · simp [hx]
  exact DFunLike.congr_fun H w

theorem coordinate_insert (x : V) (w : E K V) :
    coordinate K x (insertOperator K x w) + insertOperator K x (coordinate K x w) = w := by
  simpa [coordinate] using
    (contraction_insert (K := K) (fun y => if y = x then 1 else 0) x w)

theorem coordinate_anticomm_contraction (x : V) (a : V → K) (w : E K V) :
    coordinate K x (contraction a w) = -(contraction a (coordinate K x w)) := by
  exact DFunLike.congr_fun (contraction_anticomm a (fun y => if y = x then 1 else 0)) w

theorem dropContaining_mem_erase (G : SimpleGraph V) (D : Finset V)
    (x : V) (r : ℕ) {w : E K V} (hw : w ∈ degreeSpace G D r) :
    dropContaining K x w ∈ degreeSpace G (D.erase x) r := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [dropContaining_basis]
    split
    · exact Submodule.zero_mem _
    · rename_i hnx
      obtain ⟨hsub,hind,hc⟩ := mem_degreeFaces.mp hs
      exact basis_mem_faceSpan (mem_degreeFaces.mpr
        ⟨fun y hy => Finset.mem_erase.mpr ⟨fun e => hnx (e ▸ hy),hsub hy⟩,hind,hc⟩)
  | zero => simp
  | add z y _ _ hz hy => exact map_add (dropContaining K x) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (dropContaining K x) c z ▸ Submodule.smul_mem _ c hz

theorem degreeSpace_mem_erase_of_coordinate_zero (G : SimpleGraph V) (D : Finset V)
    (x : V) (r : ℕ) {w : E K V} (hw : w ∈ degreeSpace G D r)
    (hzero : coordinate K x w = 0) : w ∈ degreeSpace G (D.erase x) r := by
  have hh := coordinate_insert_decompose x w
  rw [hzero, map_zero, add_zero] at hh
  exact hh ▸ dropContaining_mem_erase G D x r hw

theorem coordinate_mem_outsideClosed (G : SimpleGraph V) (D : Finset V)
    (x : V) (r : ℕ) {w : E K V} (hw : w ∈ degreeSpace G D (r + 1)) :
    coordinate K x w ∈ degreeSpace G (outsideClosed G D x) r := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [coordinate_basis]
    split
    · rename_i hxs
      obtain ⟨hsub, hInd, hcard⟩ := mem_degreeFaces.mp hs
      apply Submodule.smul_mem
      apply basis_mem_faceSpan
      refine mem_degreeFaces.mpr ⟨?_, hInd.mono (Finset.erase_subset _ _), ?_⟩
      · intro y hy
        obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
        exact mem_outsideClosed.mpr ⟨hsub hy', hne, hInd hxs hy' hne.symm⟩
      · rw [Finset.card_erase_of_mem hxs, hcard]
        omega
    · exact Submodule.zero_mem _
  | zero => simp
  | add z y _ _ hz hy => exact map_add (coordinate K x) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (coordinate K x) c z ▸ Submodule.smul_mem _ c hz

theorem coordinate_zero_of_outsideClosed (G : SimpleGraph V) (D : Finset V)
    (x : V) (r : ℕ) {w : E K V} (hw : w ∈ degreeSpace G (outsideClosed G D x) r) :
    coordinate K x w = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    have hnx : x ∉ s := fun h => (mem_outsideClosed.mp ((mem_degreeFaces.mp hs).1 h)).2.1 rfl
    simp [hnx]
  | zero => simp
  | add z y _ _ hz hy => simp [hz,hy]
  | smul c z _ hz => simp [hz]

theorem insertOperator_mem_of_outsideClosed (G : SimpleGraph V) (D : Finset V) {x : V}
    (hx : x ∈ D) {r : ℕ} {w : E K V} (hw : w ∈ degreeSpace G (outsideClosed G D x) r) :
    insertOperator K x w ∈ degreeSpace G D (r + 1) := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    obtain ⟨hsub, hInd, hc⟩ := mem_degreeFaces.mp hs
    have hnx : x ∉ s := fun h => (mem_outsideClosed.mp (hsub h)).2.1 rfl
    rw [insertOperator_basis, ite_eq_right hnx]
    exact Submodule.smul_mem _ _ (basis_mem_faceSpan (mem_degreeFaces.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx,fun y hy => (mem_outsideClosed.mp (hsub hy)).1⟩,
        independent_insert_iff.mpr ⟨hInd,fun y hy => (mem_outsideClosed.mp (hsub hy)).2.2⟩,
        (Finset.card_insert_of_notMem hnx).trans (congrArg (· + 1) hc)⟩))
  | zero => simp
  | add z y _ _ hz hy => exact map_add (insertOperator K x) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (insertOperator K x) c z ▸ Submodule.smul_mem _ c hz

theorem degreeSpace_mono (G : SimpleGraph V) {D D' : Finset V} (h : D ⊆ D') (r : ℕ) :
    (degreeSpace G D r : Submodule K (E K V)) ≤ degreeSpace G D' r := by
  apply Submodule.span_mono
  rintro w ⟨s,hs,rfl⟩
  obtain ⟨hsub,hI,hr⟩ := mem_degreeFaces.mp hs
  exact ⟨s,mem_degreeFaces.mpr ⟨hsub.trans h,hI,hr⟩,rfl⟩

#print axioms degreeSpace_mem_erase_of_coordinate_zero
#print axioms coordinate_mem_outsideClosed

end HTTrees.Exterior
