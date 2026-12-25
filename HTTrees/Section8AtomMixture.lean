module

public import HTTrees.TreeJ8AtomComponent

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

def normalizedEntry (a : AtomIndex) (h : Fin 16) : ℚ := atomEntry a h / (atomEntry a 0 : ℚ)

theorem normalizedEntry_zero (a : AtomIndex) : normalizedEntry a 0 = 1 := by
  apply div_self
  exact_mod_cast (atomEntry_zero_pos a).ne'

noncomputable def groupedAtomMass {I G : Type*} [Fintype I] [DecidableEq G]
    (group : I → G) (c : I → ℚ) (m : I → AtomIndex → ℚ) (g : G) (a : AtomIndex) : ℚ :=
  ∑ i, if group i=g then c i*m i a else 0

theorem groupedAtomMass_nonneg {I G : Type*} [Fintype I] [DecidableEq G]
    (group : I → G) (c : I → ℚ) (m : I → AtomIndex → ℚ)
    (hc : ∀ i, 0≤c i) (hm : ∀ i a, 0≤m i a) :
    ∀ g a, 0≤groupedAtomMass group c m g a := by
  intro g a
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact mul_nonneg (hc i) (hm i a)
  · exact le_rfl

theorem groupedAtomMass_eval {I G : Type*} [Fintype I] [DecidableEq G]
    (group : I → G) (c : I → ℚ) (m : I → AtomIndex → ℚ) (g : G) (h : Fin 16) :
    ∑ a, groupedAtomMass group c m g a * normalizedEntry a h =
      ∑ i, if group i=g then c i*(∑ a, m i a * normalizedEntry a h) else 0 := by
  unfold groupedAtomMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases H : group i=g
  · simp [H,Finset.mul_sum,mul_assoc]
  · simp [H]

theorem groupedAtomMass_sum {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (group : I → G) (c : I → ℚ) (m : I → AtomIndex → ℚ)
    (hc : ∑ i, c i=1) (hm : ∀ i, ∑ a, m i a=1) :
    ∑ p : G × AtomIndex, groupedAtomMass group c m p.1 p.2 = 1 := by
  have E (g : G) := groupedAtomMass_eval group c m g 0
  simp only [normalizedEntry_zero,mul_one,hm] at E
  simp only [Fintype.sum_prod_type,E]
  rw [Finset.sum_comm]
  simpa using hc

/-- Finite nonnegative mixtures preserve the exact moment coordinates,
with masses kept separately for each projected group. -/
theorem atom_convex_hull_of_grouped_components {I G : Type*} [Fintype I] [Fintype G]
    [DecidableEq G] (group : I → G) (K B : I → ℕ) (r : ℕ) (hr : 62≤r)
    (hK : ∀ i, K i≤B i) (hB : ∀ i, r-1≤B i)
    (c : I → ℚ) (hc₀ : ∀ i, 0≤c i) (hc₁ : ∑ i,c i=1) :
    ∃ m : G × AtomIndex → ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      ∀ g : G,
        (∀ h : Fin 16, h.val≤14 →
          (∑ a, m (g,a) * normalizedEntry a h) = ∑ i, if group i=g
          then c i * (ForestAnalytic.chooseMoment (K i+B i) (K i) h.val /
            ForestAnalytic.chooseMoment (K i+B i) (K i) 0) else 0) ∧
        (∑ a, m (g,a) * normalizedEntry a 15) =
          ∑ i, if group i=g then c i * ((1/((K i+B i:ℕ):ℚ)) *
            (1+(K i:ℚ)/((K i+B i:ℕ):ℚ))) else 0 := by
  classical
  have E i := atom_convex_hull_of_component (hK i) (hB i) hr
  choose m hm₀ hm₁ hmH hd using E
  let e := groupedAtomMass group c m
  refine ⟨fun p => e p.1 p.2,(fun p => groupedAtomMass_nonneg group c m hc₀ hm₀ p.1 p.2),
    groupedAtomMass_sum group c m hc₁ hm₁,?_⟩
  intro g
  constructor
  · intro h hh
    dsimp only [e]
    rw [groupedAtomMass_eval]
    unfold normalizedEntry
    simp only [hmH _ _ hh]
  · dsimp only [e]
    rw [groupedAtomMass_eval]
    unfold normalizedEntry
    simp only [(hd _).1]

#print axioms atom_convex_hull_of_grouped_components

end HTTrees.Section8
