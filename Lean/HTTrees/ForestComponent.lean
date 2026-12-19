module

public import HTTrees.ForestNormalized

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

/-- Independent sets on disconnected parts are in bijection with pairs,
and their sizes add. -/
theorem independenceSeries_disjoint_union (G : SimpleGraph V) {A B : Finset V}
    (hd : Disjoint A B) (ha : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (z : R) :
    independenceSeries G (A∪B) z = independenceSeries G A z * independenceSeries G B z := by
  classical
  let F := (independentFaces G A).product (independentFaces G B)
  let f : Finset V × Finset V → Finset V := fun p => p.1 ∪ p.2
  have split (p : Finset V × Finset V) (hp : p ∈ F) :
      p.1 ⊆ A ∧ p.2 ⊆ B :=
    ⟨(mem_independentFaces.mp (Finset.mem_product.mp hp).1).1,
      (mem_independentFaces.mp (Finset.mem_product.mp hp).2).1⟩
  have cutA (p : Finset V × Finset V) (hp : p ∈ F) : f p ∩ A = p.1 := by
    ext x
    simp only [f,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨h,ha'⟩ => h.resolve_right (fun hb => Finset.disjoint_left.mp hd ha' ((split p hp).2 hb)),
      fun h => ⟨Or.inl h,(split p hp).1 h⟩⟩
  have cutB (p : Finset V × Finset V) (hp : p ∈ F) : f p ∩ B = p.2 := by
    ext x
    simp only [f,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨h,hb'⟩ => h.resolve_left (fun ha' => Finset.disjoint_left.mp hd ((split p hp).1 ha') hb'),
      fun h => ⟨Or.inr h,(split p hp).2 h⟩⟩
  have hi : Set.InjOn f (↑F : Set (Finset V × Finset V)) := by
    intro p hp q hq h
    exact Prod.ext ((cutA p hp).symm.trans ((congrArg (· ∩ A) h).trans (cutA q hq)))
      ((cutB p hp).symm.trans ((congrArg (· ∩ B) h).trans (cutB q hq)))
  have he : independentFaces G (A∪B) = F.image f := by
    ext s
    rw [mem_independentFaces,Finset.mem_image]
    constructor
    · rintro ⟨hs,hsi⟩
      refine ⟨(s∩A,s∩B),Finset.mem_product.mpr ⟨
        mem_independentFaces.mpr ⟨Finset.inter_subset_right, hsi.mono Finset.inter_subset_left⟩,
        mem_independentFaces.mpr ⟨Finset.inter_subset_right, hsi.mono Finset.inter_subset_left⟩⟩,?_⟩
      change s∩A ∪ s∩B = s
      rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hs]
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
      obtain ⟨hA,hAi⟩ := mem_independentFaces.mp h1
      obtain ⟨hB,hBi⟩ := mem_independentFaces.mp h2
      refine ⟨Finset.union_subset_union hA hB,?_⟩
      intro i hi j hj hn
      rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
      · exact hAi hi hj hn
      · exact ha i (hA hi) j (hB hj)
      · exact fun H => ha j (hA hj) i (hB hi) H.symm
      · exact hBi hi hj hn
  rw [independenceSeries,he,Finset.sum_image hi]
  simp only [independenceSeries,Finset.sum_mul,Finset.mul_sum]
  change ∑ p ∈ (independentFaces G A).product (independentFaces G B), z^(f p).card = _
  calc
    _ = ∑ t ∈ independentFaces G B, ∑ s ∈ independentFaces G A, z^(f (s,t)).card :=
      Finset.sum_product_right (independentFaces G A) (independentFaces G B) (fun p => z^(f p).card)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro s hs
      change z^(s∪t).card = z^s.card*z^t.card
      rw [Finset.card_union_of_disjoint
        (hd.mono (mem_independentFaces.mp hs).1 (mem_independentFaces.mp ht).1),pow_add]

namespace ForestAnalytic

theorem forestH_disjoint_union (G : SimpleGraph V) {A B : Finset V}
    (hd : Disjoint A B) (ha : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (m n : ℤ) :
    forestH G (A∪B) (m+n) = forestH G A m * forestH G B n := by
  simp only [forestH,independenceSeries_disjoint_union G hd ha,scaleAt,zpow_add,Units.val_mul]
  ac_rfl

#print axioms forestH_disjoint_union

end ForestAnalytic
end HTTrees
