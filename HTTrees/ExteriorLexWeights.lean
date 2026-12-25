module

public import HTTrees.ExteriorPivotClosure
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {V : Type*} [LinearOrder V]

def binaryWeight (e : V ↪ ℕ) (x : V) : ℕ := 2 ^ e x

omit [LinearOrder V] in
theorem weight_binary_eq (e : V ↪ ℕ) (s : Finset V) :
    weight (binaryWeight e) s = ∑ n ∈ s.map e, 2^n := by
  rw [Finset.sum_map]
  rfl

omit [LinearOrder V] in
theorem weight_binary_injective (e : V ↪ ℕ) : Function.Injective (weight (binaryWeight e)) := by
  intro s t h
  rw [weight_binary_eq,weight_binary_eq] at h
  exact Finset.map_injective e (Finset.geomSum_injective (n := 2) (by decide) h)

variable [Fintype V]

noncomputable def reversePosition (V : Type*) [LinearOrder V] [Fintype V] : V ↪ ℕ :=
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  ⟨fun x => (e x).rev.val, Fin.val_injective.comp (Fin.rev_injective.comp e.injective)⟩

@[simp] theorem reversePosition_lt {x y : V} :
    reversePosition V x < reversePosition V y ↔ y < x := by
  change ((Fintype.orderIsoFinOfCardEq V rfl).symm x).rev <
    ((Fintype.orderIsoFinOfCardEq V rfl).symm y).rev ↔ _
  rw [Fin.rev_lt_rev, OrderIso.lt_iff_lt]

noncomputable def lexWeight (V : Type*) [LinearOrder V] [Fintype V] : V → ℕ :=
  binaryWeight (reversePosition V)

theorem weight_lex_injective : Function.Injective (weight (lexWeight V)) :=
  weight_binary_injective (reversePosition V)

theorem weight_lex_compare (s t : Finset V) :
    weight (lexWeight V) t < weight (lexWeight V) s ↔
      ∃ x ∈ s, x ∉ t ∧ ∀ y ∈ t, y ∉ s → x < y := by
  let e := reversePosition V
  change weight (binaryWeight e) t < weight (binaryWeight e) s ↔ _
  rw [weight_binary_eq,weight_binary_eq,
    Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (n := 2) (by decide),
    Finset.Colex.lt_iff_exists_forall_lt]
  change (∃ z ∈ s.map e, z ∉ t.map e ∧ ∀ y ∈ t.map e, y ∉ s.map e → y < z) ↔ _
  have hmem {x : V} {s : Finset V} : e x ∈ s.map e ↔ x ∈ s := Finset.mem_map' e
  constructor
  · intro ⟨z,hzs,hzt,hmax⟩
    obtain ⟨x,hxs,rfl⟩ := Finset.mem_map.mp hzs
    refine ⟨x,hxs,fun hx => hzt (hmem.mpr hx),fun y hyt hys => ?_⟩
    exact reversePosition_lt.mp (hmax _ (hmem.mpr hyt) (fun h => hys (hmem.mp h)))
  · intro ⟨x,hxs,hxt,hmin⟩
    refine ⟨e x,hmem.mpr hxs,fun hx => hxt (hmem.mp hx),fun z hzt hzs => ?_⟩
    obtain ⟨y,hyt,rfl⟩ := Finset.mem_map.mp hzt
    exact reversePosition_lt.mpr (hmin y hyt (fun h => hzs (hmem.mpr h)))

#print axioms weight_lex_compare

end HTTrees.Exterior
