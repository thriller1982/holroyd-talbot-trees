module

public import HTTrees.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_maximal_extending {G : SimpleGraph V} {s : Finset V}
    (hs : Independent G s) : ∃ t, MaximalIndependent G t ∧ s ⊆ t := by
  classical
  let C := (Finset.univ : Finset (Finset V)).filter fun t => Independent G t ∧ s ⊆ t
  have memC (t : Finset V) : t ∈ C ↔ Independent G t ∧ s ⊆ t := by simp [C]
  obtain ⟨t, ht, hmax⟩ :=
    Finset.exists_max_image C Finset.card ⟨s, (memC s).mpr ⟨hs, fun _ h => h⟩⟩
  obtain ⟨htI, hst⟩ := (memC t).mp ht
  refine ⟨t, ⟨htI, ?_⟩, hst⟩
  intro u hu htu
  have hz := hmax u ((memC u).mpr ⟨hu, hst.trans htu⟩)
  rw [Finset.eq_of_subset_of_card_le htu hz]

omit [Fintype V] in
private theorem eq_pair {s : Finset V} {u v : V}
    (huv : u ≠ v) (hu : u ∈ s) (hv : v ∈ s) (hs : s.card = 2) :
    s = {u, v} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · obtain rfl := Finset.mem_singleton.mp hx
      exact hv
  · simp [huv, hs]

omit [Fintype V] in
/-- Every nontrivial intersecting family of pairs lies in a triangle. -/
theorem rankTwo_triangle {F : Finset (Finset V)}
    (hunif : ∀ s ∈ F, s.card = 2) (hI : Intersecting F)
    (hne : F.Nonempty) (hcenter : ¬ ∃ x : V, ∀ s ∈ F, x ∈ s) :
    ∃ u v w : V, ∀ s ∈ F, s = {u, v} ∨ s = {v, w} ∨ s = {u, w} := by
  classical
  have meet {s t : Finset V} (hs : s ∈ F) (ht : t ∈ F) : ∃ v ∈ s, v ∈ t :=
    intersecting_meet (r := 2) (by decide) hunif hI hs ht
  have missing (x : V) : ∃ s ∈ F, x ∉ s := by
    by_contra hn
    exact hcenter ⟨x, fun s hs => Classical.byContradiction fun hx => hn ⟨s, hs, hx⟩⟩
  obtain ⟨A, hA⟩ := hne
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hunif A hA)
  obtain ⟨B, hB, hBu⟩ := missing u
  obtain ⟨C, hC, hCv⟩ := missing v
  have hBv : v ∈ B := by
    obtain ⟨x, hx, hxB⟩ := meet hA hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hBu hxB)
    · exact hxB
  have hCu : u ∈ C := by
    obtain ⟨x, hx, hxC⟩ := meet hA hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hxC
    · exact False.elim (hCv hxC)
  obtain ⟨w, hwB, hwC⟩ := meet hB hC
  have hvw : v ≠ w := fun e => hCv (e ▸ hwC)
  have huw : u ≠ w := fun e => hBu (e ▸ hwB)
  have eB := eq_pair hvw hBv hwB (hunif B hB)
  have eC := eq_pair huw hCu hwC (hunif C hC)
  refine ⟨u, v, w, fun D hD => ?_⟩
  by_cases hu : u ∈ D
  · by_cases hv : v ∈ D
    · exact Or.inl (eq_pair huv hu hv (hunif D hD))
    · obtain ⟨x, hx, hxD⟩ := meet hB hD
      rw [eB] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact False.elim (hv hxD)
      · exact Or.inr (Or.inr (eq_pair huw hu hxD (hunif D hD)))
  · have hv : v ∈ D := by
      obtain ⟨x, hx, hxD⟩ := meet hA hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact False.elim (hu hxD)
      · exact hxD
    obtain ⟨x, hx, hxD⟩ := meet hC hD
    rw [eC] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hu hxD)
    · exact Or.inr (Or.inl (eq_pair hvw hv hxD (hunif D hD)))

theorem rankTwo_star_ge_three {G : SimpleGraph V} (hr : InRange G 2) (v : V) :
    3 ≤ (star G 2 v).card := by
  classical
  have hs : Independent G ({v} : Finset V) := by
    change ((↑({v} : Finset V)) : Set V).Pairwise (fun a b => ¬ G.Adj a b)
    simp
  obtain ⟨T, hT, hsT⟩ := exists_maximal_extending hs
  have hv : v ∈ T := hsT (by simp)
  have hc : 4 ≤ T.card := hr.2 T hT
  let f (u : V) : Finset V := {v, u}
  have hinj : Set.InjOn f (↑(T.erase v) : Set V) := by
    intro a ha b hb he
    have ha' : a ≠ v := (Finset.mem_erase.mp ha).1
    have hmem : a ∈ f b := by rw [← he]; simp [f]
    simpa [f, ha'] using hmem
  have hsub : (T.erase v).image f ⊆ star G 2 v := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
    have hsub : f u ⊆ T := by simp [f, hv, huT, Finset.insert_subset_iff]
    refine mem_star.mpr ⟨by simp [f, Ne.symm hne], hT.1.mono hsub, by simp [f]⟩
  have hl := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hv] at hl
  omega

theorem rankTwo {G : SimpleGraph V} [Nonempty V] {F : Finset (Finset V)}
    (hr : InRange G 2) (hF : UniformIndependent G 2 F) (hI : Intersecting F) :
    BoundedByStar G 2 F := by
  classical
  by_cases hcent : ∃ v, ∀ s ∈ F, v ∈ s
  · obtain ⟨v, hv⟩ := hcent
    exact boundedByStar_of_common hF hv
  let v : V := Classical.choice ‹Nonempty V›
  refine ⟨v, le_trans ?_ (rankTwo_star_ge_three hr v)⟩
  by_cases hn : F.Nonempty
  · obtain ⟨a, b, c, ht⟩ := rankTwo_triangle (fun s hs => (hF s hs).1) hI hn hcent
    have hsub : F ⊆ ({ {a,b}, {b,c}, {a,c} } : Finset (Finset V)) := by
      intro s hs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using ht s hs
    have hh := Finset.card_le_card hsub
    have hh' : ({ {a,b}, {b,c}, {a,c} } : Finset (Finset V)).card ≤ 3 := by
      have h1 := Finset.card_insert_le ({a,b} : Finset V) ({ {b,c}, {a,c} } : Finset (Finset V))
      have h2 := Finset.card_insert_le ({b,c} : Finset V) ({ {a,c} } : Finset (Finset V))
      simp only [Finset.card_singleton] at h2
      omega
    exact hh.trans hh'
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem rankLETwo {G : SimpleGraph V} [Nonempty V] {r : ℕ} {F : Finset (Finset V)}
    (hr : InRange G r) (h₂ : r ≤ 2) (hF : UniformIndependent G r F) (hI : Intersecting F) :
    BoundedByStar G r F := by
  have h₁ := hr.1
  have h : r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl
  · exact rankOne hF hI
  · exact rankTwo hr hF hI

#print axioms rankLETwo

end HTTrees
