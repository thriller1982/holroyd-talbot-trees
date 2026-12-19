module

public import HTTrees.ColexShadowTransport
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def EligibleShadowMinimum (D B : Finset α) (r : ℕ) : Prop :=
  ∀ F⊆eligibleSets D B r, ∀ P,
    ColexRelativeInitial (eligibleSets D B r) P → P.card≤F.card → (shadow P).card≤(shadow F).card

def BlockInitial (D B : Finset α) : Prop :=
  B⊆D ∧ ∀ x∈B,∀ y∈D,y<x → y∈B

theorem colexFamilyMap_preimage {e : α ↪o β} {P : Finset (Finset β)} {D : Finset (Finset α)}
    (h : P⊆colexFamilyMap e D) : ∃ Q⊆D,colexFamilyMap e Q=P := by
  obtain ⟨Q,hQ,hEq⟩ := Finset.subset_map_iff.mp h
  exact ⟨Q,hQ,hEq.symm⟩

theorem eligibleShadowMinimum_map_iff (e : α ↪o β) (D B : Finset α) (r : ℕ) :
    EligibleShadowMinimum (D.map e.toEmbedding) (B.map e.toEmbedding) r ↔
      EligibleShadowMinimum D B r := by
  constructor
  · intro H F hF P hP hc
    have H₀ : colexFamilyMap e F⊆eligibleSets (D.map e.toEmbedding) (B.map e.toEmbedding) r :=
      (colexFamilyMap_eligibleSets e D B r) ▸ colexFamilyMap_subset.mpr hF
    have H₁ : ColexRelativeInitial (eligibleSets (D.map e.toEmbedding) (B.map e.toEmbedding) r)
        (colexFamilyMap e P) :=
      (colexFamilyMap_eligibleSets e D B r) ▸ (colexFamilyMap_relativeInitial e _ _).mpr hP
    have E := H _ H₀ _ H₁ (by simpa only [colexFamilyMap_card] using hc)
    simpa only [colexFamilyMap_shadow,colexFamilyMap_card] using E
  · intro H F hF P hP hc
    rw [← colexFamilyMap_eligibleSets] at hF hP
    obtain ⟨F₀,hF₀,rfl⟩ := colexFamilyMap_preimage hF
    obtain ⟨P₀,hP₀,rfl⟩ := colexFamilyMap_preimage hP.1
    have E := H _ hF₀ _ ((colexFamilyMap_relativeInitial e _ _).mp hP)
      (by simpa only [colexFamilyMap_card] using hc)
    simpa only [colexFamilyMap_shadow,colexFamilyMap_card] using E

theorem blockInitial_map_iff (e : α ↪o β) (D B : Finset α) :
    BlockInitial (D.map e.toEmbedding) (B.map e.toEmbedding) ↔ BlockInitial D B := by
  constructor
  · intro ⟨h,h'⟩
    refine ⟨Finset.map_subset_map.mp h,?_⟩
    intro x hx y hy hyx
    exact (Finset.mem_map' _).mp (h' _ (Finset.mem_map_of_mem e.toEmbedding hx) _ (Finset.mem_map_of_mem e.toEmbedding hy)
      (e.strictMono hyx))
  · intro ⟨h,h'⟩
    refine ⟨Finset.map_subset_map.mpr h,?_⟩
    intro x hx y hy hyx
    obtain ⟨x₀,hx₀,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map_of_mem e.toEmbedding (h' x₀ hx₀ y₀ hy₀ (e.lt_iff_lt.mp hyx))

/-- Strong induction on the domain size may be carried out on Fin n:
a deletion is handled by reindexing with the sorted embedding. -/
theorem eligibleShadowMinimum_smaller_domains {n r : ℕ}
    (IH : ∀ k<n,∀ (B : Finset (Fin k)) (q : ℕ),
      BlockInitial univ B → EligibleShadowMinimum univ B q)
    (D B : Finset α) (hD : D.card<n) (hB : BlockInitial D B) :
    EligibleShadowMinimum D B r := by
  let e := D.orderEmbOfFin rfl
  have E : (univ : Finset (Fin D.card)).map e.toEmbedding=D := D.map_orderEmbOfFin_univ rfl
  have hsub : B⊆(univ : Finset (Fin D.card)).map e.toEmbedding := E.symm ▸ hB.1
  obtain ⟨B',_,hE⟩ := Finset.subset_map_iff.mp hsub
  have hB' : BlockInitial (univ : Finset (Fin D.card)) B' :=
    (blockInitial_map_iff e _ _).mp (by rwa [E,← hE])
  have H := (eligibleShadowMinimum_map_iff e univ B' r).mpr (IH D.card hD B' r hB')
  rwa [E,← hE] at H

theorem initialSeg_iff_relativeInitial_powerset [Fintype α] {P : Finset (Finset α)} {r : ℕ} :
    IsInitSeg P r ↔ ColexRelativeInitial (univ.powersetCard r) P := by
  constructor
  · intro h
    refine ⟨fun x hx => mem_powersetCard.mpr ⟨subset_univ _,h.1 hx⟩,?_⟩
    intro x hx y hy hyx
    rcases hyx.eq_or_lt with e|e
    · exact (toColex_inj.mp e).symm ▸ hx
    · exact h.2 hx ⟨e,(mem_powersetCard.mp hy).2⟩
  · intro h
    exact ⟨fun x hx => (mem_powersetCard.mp (h.1 hx)).2,
      fun x y hx hy => h.2 x hx y (mem_powersetCard.mpr ⟨subset_univ _,hy.2⟩) hy.1.le⟩

theorem colexRelativeInitial_shadow_eligible {D B : Finset α} (hbD : B⊆D)
    {r : ℕ} {P : Finset (Finset α)} (hP : ColexRelativeInitial (eligibleSets D B r) P)
    {b : α} (hb : b∈B) (hmin : ∀ a∈D,b≤a) :
    ColexRelativeInitial (D.powersetCard (r-1)) (shadow P) := by
  let e := D.orderEmbOfFin rfl
  have E : (univ : Finset (Fin D.card)).map e.toEmbedding=D := D.map_orderEmbOfFin_univ rfl
  have hsub : B⊆(univ : Finset (Fin D.card)).map e.toEmbedding := E.symm ▸ hbD
  obtain ⟨B',_,hE⟩ := Finset.subset_map_iff.mp hsub
  have Psub : P⊆colexFamilyMap e (eligibleSets univ B' r) := by
    rw [colexFamilyMap_eligibleSets,E,← hE]
    exact hP.1
  obtain ⟨P',_,hP'⟩ := colexFamilyMap_preimage Psub
  have H : ColexRelativeInitial (eligibleSets univ B' r) P' :=
    (colexFamilyMap_relativeInitial e _ _).mp (by rwa [colexFamilyMap_eligibleSets,E,← hE,hP'])
  have H' : EligibleColexInitial B' P' r := H
  have Hb : b∈B'.map e.toEmbedding := hE ▸ hb
  obtain ⟨b',hb',he⟩ := Finset.mem_map.mp Hb
  have min' (x : Fin D.card) : b'≤x := e.le_iff_le.mp
    (by rw [show e b'=b from he]; exact hmin _ (D.orderEmbOfFin_mem rfl x))
  have C := initialSeg_iff_relativeInitial_powerset.mp (eligible_colex_initial_shadow_initial H' hb' min')
  have L := (colexFamilyMap_relativeInitial e _ _).mpr C
  rwa [colexFamilyMap_powersetCard,E,← colexFamilyMap_shadow,hP'] at L

theorem colexRelativeInitial_shadow {D : Finset α} {r : ℕ} {P : Finset (Finset α)}
    (hP : ColexRelativeInitial (D.powersetCard r) P) :
    ColexRelativeInitial (D.powersetCard (r-1)) (shadow P) := by
  let e := D.orderEmbOfFin rfl
  have E : (univ : Finset (Fin D.card)).map e.toEmbedding=D := D.map_orderEmbOfFin_univ rfl
  have Psub : P⊆colexFamilyMap e (univ.powersetCard r) := by
    rw [colexFamilyMap_powersetCard,E]; exact hP.1
  obtain ⟨P',_,hP'⟩ := colexFamilyMap_preimage Psub
  have H : ColexRelativeInitial (univ.powersetCard r) P' :=
    (colexFamilyMap_relativeInitial e _ _).mp (by rwa [colexFamilyMap_powersetCard,E,hP'])
  have C := initialSeg_iff_relativeInitial_powerset.mp (initialSeg_iff_relativeInitial_powerset.mpr H).shadow
  have L := (colexFamilyMap_relativeInitial e _ _).mpr C
  rwa [colexFamilyMap_powersetCard,E,← colexFamilyMap_shadow,hP'] at L

theorem ordinaryShadowMinimum_relative (D : Finset α) {r : ℕ} {F P : Finset (Finset α)}
    (hF : F⊆D.powersetCard r)
    (hP : ColexRelativeInitial (D.powersetCard r) P) (hC : P.card≤F.card) :
    (shadow P).card≤(shadow F).card := by
  let e := D.orderEmbOfFin rfl
  have E : (univ : Finset (Fin D.card)).map e.toEmbedding=D := D.map_orderEmbOfFin_univ rfl
  have Fsub : F⊆colexFamilyMap e (univ.powersetCard r) := by
    rwa [colexFamilyMap_powersetCard,E]
  have Psub : P⊆colexFamilyMap e (univ.powersetCard r) := by
    rw [colexFamilyMap_powersetCard,E]; exact hP.1
  obtain ⟨F',hF',hFE⟩ := colexFamilyMap_preimage Fsub
  obtain ⟨P',_,hPE⟩ := colexFamilyMap_preimage Psub
  have H : ColexRelativeInitial (univ.powersetCard r) P' :=
    (colexFamilyMap_relativeInitial e _ _).mp (by rwa [colexFamilyMap_powersetCard,E,hPE])
  have HF : (F' : Set (Finset (Fin D.card))).Sized r :=
    fun x hx => (Finset.mem_powersetCard.mp (hF' hx)).2
  have HC : P'.card≤F'.card := by
    rw [← hFE,← hPE,colexFamilyMap_card,colexFamilyMap_card] at hC
    exact hC
  have L := kruskal_katona HF HC (initialSeg_iff_relativeInitial_powerset.mpr H)
  rwa [← hFE,← hPE,colexFamilyMap_shadow,colexFamilyMap_shadow,colexFamilyMap_card,colexFamilyMap_card]

#print axioms eligibleShadowMinimum_smaller_domains

end HTTrees
