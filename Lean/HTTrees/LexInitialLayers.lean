module

public import HTTrees.LexUpperShadow
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace HTTrees

open Finset
open Finset.Colex

theorem finite_segment_exists {α : Type*} [LinearOrder α] (R : Finset α)
    {t : ℕ} (ht : t ≤ R.card) :
    ∃ S : Finset α, S ⊆ R ∧ S.card = t ∧
      ∀ a ∈ S, ∀ b ∈ R, b < a → b ∈ S := by
  classical
  let f := R.orderEmbOfFin rfl
  let g := R.orderEmbOfCardLe ht
  let S := Finset.univ.map g.toEmbedding
  refine ⟨S,?_,by simp [S],?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact R.orderEmbOfCardLe_mem ht i
  · intro a ha b hb hba
    obtain ⟨i,hi,hia⟩ := Finset.mem_map.mp ha
    have H := R.map_orderEmbOfFin_univ rfl
    have hb' : b ∈ Finset.univ.map f.toEmbedding := H.symm ▸ hb
    obtain ⟨j,hj,hjb⟩ := Finset.mem_map.mp hb'
    change f j = b at hjb
    change f (Fin.castLE ht i) = a at hia
    have hj' : j < Fin.castLE ht i := f.lt_iff_lt.mp (by simpa only [hjb,hia] using hba)
    let u : Fin t := ⟨j.val,lt_trans hj' i.isLt⟩
    exact Finset.mem_map.mpr ⟨u,Finset.mem_univ _,hjb⟩

theorem exists_colex_initial_card {n r t : ℕ} (ht : t ≤ n.choose r) :
    ∃ P : Finset (Finset (Fin n)), P.card=t ∧ IsInitSeg P r := by
  classical
  let R : Finset (Colex (Finset (Fin n))) := (Finset.univ.powersetCard r).image toColex
  have Hcard : R.card = n.choose r := by
    dsimp only [R]
    rw [Finset.card_image_of_injective _ toColex.injective,Finset.card_powersetCard,
      Finset.card_univ,Fintype.card_fin]
  obtain ⟨S,hSR,hcard,hS⟩ := finite_segment_exists R (t:=t) (by rwa [Hcard])
  let P : Finset (Finset (Fin n)) := S.image ofColex
  refine ⟨P,by dsimp only [P]; rw [Finset.card_image_of_injective _ ofColex.injective,hcard],?_⟩
  have hRank : (P : Set (Finset (Fin n))).Sized r := by
    intro A hA
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp (hSR hs)
    exact (Finset.mem_powersetCard.mp hB).2
  refine ⟨hRank,?_⟩
  intro u v hu hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  have hvr : toColex v ∈ R := Finset.mem_image.mpr
    ⟨v,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hv.2⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨toColex v,hS a ha _ hvr hv.1,rfl⟩

/-- An initial lex segment exists at every cardinality in a layer. -/
theorem exists_lex_initial_card {n r t : ℕ} (hr : r ≤ n) (ht : t ≤ n.choose r) :
    ∃ P : Finset (Finset (Fin n)), P.card=t ∧ LexInitial P r := by
  classical
  have he : n.choose (n-r) = n.choose r := Nat.choose_symm hr
  obtain ⟨Q,hQ,hcolex⟩ := exists_colex_initial_card (n:=n) (r:=n-r) (t:=t) (by rwa [he])
  let P := Q.image reverseCompl
  refine ⟨P,by dsimp only [P]; rw [Finset.card_image_of_injective _ (reverseCompl_injective n),hQ],?_⟩
  have hRank : (P : Set (Finset (Fin n))).Sized r := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    rw [card_reverseCompl,hcolex.1 hB]
    omega
  refine ⟨hRank,?_⟩
  intro A hA B hB hlex
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hA
  have hlt : toColex (reverseCompl B) < toColex C := by
    have H := lexEarlier_iff_reverseCompl_colex.mp hlex
    rwa [reverseCompl_reverseCompl] at H
  have HH := hcolex.2 hC ⟨hlt,by rw [card_reverseCompl,hB]⟩
  exact Finset.mem_image.mpr ⟨reverseCompl B,HH,reverseCompl_reverseCompl B⟩

/-- Complementation without reversal reverses the lex order. -/
theorem lexEarlier_compl {n : ℕ} {A B : Finset (Fin n)} :
    lexEarlier A B ↔ lexEarlier Bᶜ Aᶜ := by
  classical
  simp only [lexEarlier,Finset.mem_compl,not_not]
  constructor <;> rintro ⟨i,hi,h'i,H⟩
  · exact ⟨i,h'i,hi,fun y hy hy' => H y hy' hy⟩
  · exact ⟨i,h'i,hi,fun y hy hy' => H y hy' hy⟩

#print axioms exists_lex_initial_card
#print axioms lexEarlier_compl

end HTTrees
