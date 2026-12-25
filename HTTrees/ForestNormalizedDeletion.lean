module

public import HTTrees.ForestNormalized

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem forestH_isolated (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x ∈ D) (hi : ∀ y ∈ D, ¬ G.Adj x y) (m : ℤ) :
    forestH G D m = forestH G (D.erase x) (m-1) := by
  simp only [forestH]
  rw [independenceSeries_isolated G D hx hi,← mul_assoc,scaleAt_mul_one_add_ratio]

theorem forestH_erase_comparison {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {x : V} (hx : x ∈ D) {m : ℤ} (hm : IsAdmissible G D m) :
    CoeffNN (forestH G D m - forestH G (D.erase x) m) := by
  rw [forestH_delete G D hx m]
  rw [add_sub_cancel_left]
  exact coeffNN_X.mul (coeffNN_forestH hG (hm.outsideClosed hx))

/-- The outstanding monotonicity of (E3), exposed as an interface so
the remaining forest differential cases can use the same statement. -/
def ForestCoefficientComparison (G : SimpleGraph V) : Prop :=
  ∀ (J D : Finset V) (m : ℤ), J ⊆ D → IsAdmissible G J m → IsAdmissible G D m →
    CoeffNN (forestH G D m-forestH G J m)

theorem forestH_comparison_nonpositive_parameter {G : SimpleGraph V}
    {J D : Finset V} (hJD : J ⊆ D) {m : ℤ} (hm : m ≤ 0) :
    CoeffNN (forestH G D m-forestH G J m) := by
  have hfaces : independentFaces G J ⊆ independentFaces G D := by
    intro s hs
    have H := mem_independentFaces.mp hs
    exact mem_independentFaces.mpr ⟨H.1.trans hJD,H.2⟩
  have hscale : CoeffNN (scaleAt m) := by
    have he : m = -(Int.toNat (-m) : ℤ) := by omega
    rw [he,scaleAt_neg]
    exact (coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow _
  simp only [forestH,← mul_sub]
  apply hscale.mul
  simp only [independenceSeries,← Finset.sum_sdiff hfaces,add_sub_cancel_right]
  intro n
  rw [map_sum]
  exact Finset.sum_nonneg fun s _ => (coeffNN_ratio.pow s.card) n

theorem IsAdmissible.add_isolate {G : SimpleGraph V} {D : Finset V}
    {x : V} (hx : x ∉ D) (hiso : ∀ y ∈ D, ¬ G.Adj x y)
    {m : ℤ} (hm : IsAdmissible G D m) :
    IsAdmissible G (insert x D) (m+1) := by
  intro s hs
  have hxs : x ∈ s := by
    by_contra hn
    obtain ⟨y,hy,hxy⟩ := hs.2.2 x (Finset.mem_insert_self _ _) hn
    rcases Finset.mem_insert.mp (hs.1 hy) with e | hyD
    · exact hxy.ne e.symm
    · exact hiso y hyD hxy
  have hsub : s.erase x ⊆ D := by
    intro y hy
    obtain ⟨hn,hs'⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp (hs.1 hs')).resolve_left hn
  have hmax : MaximalIn G D (s.erase x) := by
    refine ⟨hsub,hs.2.1.mono (Finset.erase_subset _ _),?_⟩
    intro y hyD hyn
    have hynx : y ≠ x := fun e => hx (e ▸ hyD)
    have hys : y ∉ s := fun hs' => hyn (Finset.mem_erase.mpr ⟨hynx,hs'⟩)
    obtain ⟨z,hzs,hyz⟩ := hs.2.2 y (Finset.mem_insert_of_mem hyD) hys
    refine ⟨z,Finset.mem_erase.mpr ⟨?_,hzs⟩,hyz⟩
    intro hz
    exact hiso _ hyD (hz ▸ hyz.symm)
  have hc := Finset.card_erase_add_one hxs
  have H := hm (s.erase x) hmax
  omega

#print axioms forestH_erase_comparison
#print axioms forestH_comparison_nonpositive_parameter
#print axioms IsAdmissible.add_isolate

end HTTrees.ForestAnalytic
