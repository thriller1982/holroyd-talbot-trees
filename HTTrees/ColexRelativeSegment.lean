module

public import HTTrees.RelativeInitialSegment
public import HTTrees.EligibleLastSection

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α : Type*} [LinearOrder α]

/-- Initial segment inside an explicitly given finite colex domain. -/
def ColexRelativeInitial (D P : Finset (Finset α)) : Prop :=
  P⊆D ∧ ∀ x∈P,∀ y∈D,toColex y≤toColex x → y∈P

def colexEmbed (α : Type*) : Finset α ↪ Colex (Finset α) :=
  ⟨toColex,fun _ _ h => toColex_inj.mp h⟩

theorem colexRelativeInitial_iff (D P : Finset (Finset α)) :
    ColexRelativeInitial D P ↔ RelativeInitial (D.map (colexEmbed α)) (P.map (colexEmbed α)) := by
  constructor
  · intro ⟨h,h'⟩
    refine ⟨Finset.map_subset_map.mpr h,?_⟩
    intro x hx y hy hx'
    obtain ⟨x₀,hx₀,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨y₀,h' x₀ hx₀ y₀ hy₀ hx',rfl⟩
  · intro ⟨h,h'⟩
    refine ⟨Finset.map_subset_map.mp h,?_⟩
    intro x hx y hy hx'
    have M := h' _ (Finset.mem_map_of_mem (colexEmbed α) hx) _ (Finset.mem_map_of_mem (colexEmbed α) hy) hx'
    exact (Finset.mem_map' _).mp M

theorem colexRelativeInitial_exists (D : Finset (Finset α)) {k : ℕ} (h : k≤D.card) :
    ∃ P : Finset (Finset α), ColexRelativeInitial D P ∧ P.card=k := by
  classical
  let e := colexEmbed α
  obtain ⟨Q,hQ,hc⟩ := relativeInitial_exists (D.map e) (by rwa [Finset.card_map] : k≤(D.map e).card)
  obtain ⟨P,hP,hEQ⟩ := Finset.subset_map_iff.mp hQ.1
  refine ⟨P,(colexRelativeInitial_iff D P).mpr ?_,?_⟩
  · change RelativeInitial (D.map e) (P.map e)
    rwa [← hEQ]
  · rwa [hEQ,Finset.card_map] at hc

theorem colexRelativeInitial_subset_of_card_le {D S T : Finset (Finset α)}
    (hS : ColexRelativeInitial D S) (hT : ColexRelativeInitial D T)
    (h : S.card≤T.card) : S⊆T := by
  apply (Finset.map_subset_map (f:=colexEmbed α)).mp
  exact relativeInitial_subset_of_card_le ((colexRelativeInitial_iff _ _).mp hS)
    ((colexRelativeInitial_iff _ _).mp hT) (by simpa only [Finset.card_map] using h)

def colexBits {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ x∈S,2^x.val

theorem colexBits_strict {n : ℕ} {S T : Finset (Fin n)} (h : toColex S<toColex T) :
    colexBits S<colexBits T := by
  simp only [colexBits]
  simp_rw [← Finset.sum_image Fin.val_injective.injOn]
  rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,toColex_image_lt_toColex_image Fin.val_strictMono]
  exact h

theorem ColexRelativeInitial.sum_bits_lt_of_ne {n : ℕ} {D S T : Finset (Finset (Fin n))}
    (hT : ColexRelativeInitial D T) (hS : S⊆D) (hcard : T.card=S.card) (hne : T≠S) :
    (∑ x∈T,colexBits x)<∑ x∈S,colexBits x := by
  let e := colexEmbed (Fin n)
  have H := RelativeInitial.sum_lt_of_ne ((colexRelativeInitial_iff _ _).mp hT)
    (Finset.map_subset_map.mpr hS : S.map e⊆D.map e)
    (by simpa only [Finset.card_map] using hcard : (T.map e).card=(S.map e).card)
    (by exact fun h => hne (Finset.map_injective _ h))
    (w:=fun x : Colex (Finset (Fin n)) => colexBits (ofColex x))
    (fun _ _ h => colexBits_strict h)
  rw [Finset.sum_map,Finset.sum_map] at H
  exact H

#print axioms ColexRelativeInitial.sum_bits_lt_of_ne

end HTTrees
