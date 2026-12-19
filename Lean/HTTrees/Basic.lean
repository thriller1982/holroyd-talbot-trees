module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset

/-! The finite-tree Holroyd–Talbot bound, with independent sets represented
by finsets, and the rank hypothesis stated using all maximal independent sets. -/

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Independent (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsIndepSet (s : Set V)

def MaximalIndependent (G : SimpleGraph V) (s : Finset V) : Prop :=
  Independent G s ∧ ∀ t : Finset V, Independent G t → s ⊆ t → t ⊆ s

def InRange (G : SimpleGraph V) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ s : Finset V, MaximalIndependent G s → 2 * r ≤ s.card

def UniformIndependent (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, s.card = r ∧ Independent G s

def Intersecting (F : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∃ x ∈ s, x ∈ t

noncomputable def star (G : SimpleGraph V) (r : ℕ) (v : V) : Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard r).filter (fun s => Independent G s ∧ v ∈ s)

@[simp] theorem mem_star {G : SimpleGraph V} {r : ℕ} {v : V} {s : Finset V} :
    s ∈ star G r v ↔ s.card = r ∧ Independent G s ∧ v ∈ s := by
  classical
  simp [star, Finset.mem_powersetCard]

def BoundedByStar (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)) : Prop :=
  ∃ v : V, F.card ≤ (star G r v).card

/-- This is the manuscript's main claim. Naming the proposition does not
assert it. The finite nonempty hypothesis is expressed by the vertex type. -/
def FiniteTreeBound : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)),
    G.IsTree → InRange G r → UniformIndependent G r F → Intersecting F →
      BoundedByStar G r F

theorem boundedByStar_of_common {G : SimpleGraph V} {r : ℕ} {F : Finset (Finset V)}
    (hF : UniformIndependent G r F) {v : V} (hv : ∀ s ∈ F, v ∈ s) :
    BoundedByStar G r F :=
  ⟨v, Finset.card_le_card fun s hs => mem_star.mpr ⟨(hF s hs).1, (hF s hs).2, hv s hs⟩⟩

omit [Fintype V] in
theorem intersecting_meet {r : ℕ} {F : Finset (Finset V)}
    (hr : 0 < r) (hunif : ∀ s ∈ F, s.card = r) (hF : Intersecting F)
    {s t : Finset V} (hs : s ∈ F) (ht : t ∈ F) : ∃ v ∈ s, v ∈ t := by
  by_cases h : s = t
  · subst t
    have hp : 0 < s.card := by rwa [hunif s hs]
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
    exact ⟨v, hv, hv⟩
  · exact hF s hs t ht h

theorem rankOne {G : SimpleGraph V} [Nonempty V] {F : Finset (Finset V)}
    (hF : UniformIndependent G 1 F) (hI : Intersecting F) : BoundedByStar G 1 F := by
  classical
  by_cases h : F.Nonempty
  · obtain ⟨s, hs⟩ := h
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hF s hs).1
    apply boundedByStar_of_common hF (v := v)
    intro t ht
    obtain ⟨w, hw, hwt⟩ :=
      intersecting_meet (r := 1) (by decide) (fun u hu => (hF u hu).1) hI hs ht
    simpa only [Finset.mem_singleton.mp hw] using hwt
  · refine ⟨Classical.choice ‹Nonempty V›, ?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

end HTTrees
