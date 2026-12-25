module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HTTrees

variable {α : Type*} [LinearOrder α]

/-- Initial segment of a specified finite ordered region. -/
def RelativeInitial (D S : Finset α) : Prop :=
  S⊆D ∧ ∀ x∈S,∀ y∈D,y≤x → y∈S

theorem relativeInitial_exists (D : Finset α) {k : ℕ} (hk : k≤D.card) :
    ∃ S : Finset α, RelativeInitial D S ∧ S.card=k := by
  let f := D.orderEmbOfCardLe hk
  let E := D.orderEmbOfFin rfl
  let S := (Finset.univ : Finset (Fin k)).map f.toEmbedding
  have E' (i : Fin k) : f i=E (Fin.castLE hk i) := rfl
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact D.orderEmbOfCardLe_mem hk i
  · intro x hx y hy hyx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    change y≤f i at hyx
    rw [E'] at hyx
    have H : y∈Set.range E := by rw [show Set.range E=(D : Set α) from D.range_orderEmbOfFin rfl]; exact hy
    obtain ⟨j,rfl⟩ := H
    have J : j≤Fin.castLE hk i := E.le_iff_le.mp hyx
    let u : Fin k := ⟨j.val,lt_of_le_of_lt J i.isLt⟩
    refine Finset.mem_map.mpr ⟨u,Finset.mem_univ _,?_⟩
    change f u=E j
    rw [E',show Fin.castLE hk u=j from Fin.ext rfl]
  · simp [S]

theorem relativeInitial_nested {D S T : Finset α}
    (hS : RelativeInitial D S) (hT : RelativeInitial D T) : S⊆T ∨ T⊆S := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h.1
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp h.2
  rcases le_total x y with e|e
  · exact hx' (hT.2 y hy x (hS.1 hx) e)
  · exact hy' (hS.2 x hx y (hT.1 hy) e)

theorem relativeInitial_subset_of_card_le {D S T : Finset α}
    (hS : RelativeInitial D S) (hT : RelativeInitial D T) (h : S.card≤T.card) : S⊆T := by
  rcases relativeInitial_nested hS hT with e|e
  · exact e
  · exact (Finset.eq_of_subset_of_card_le e h).ge

theorem RelativeInitial.sum_lt_of_ne {D S T : Finset α}
    (hT : RelativeInitial D T) (hS : S⊆D) (hcard : T.card=S.card)
    (hne : T≠S) {w : α→ℕ} (hw : StrictMono w) :
    (∑ x∈T,w x)<∑ x∈S,w x := by
  classical
  have E : (T\S).card=(S\T).card := by
    rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm S T,hcard]
  have HT : (T\S).Nonempty := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h) hcard.ge)
  have HS : (S\T).Nonempty := Finset.card_pos.mp (E ▸ Finset.card_pos.mpr HT)
  let t := (T\S).max' HT
  have ht := Finset.mem_sdiff.mp (Finset.max'_mem _ HT)
  have order (x : α) (hx : x∈S\T) : t<x := by
    obtain ⟨H,K⟩ := Finset.mem_sdiff.mp hx
    exact lt_of_not_ge (fun e => K (hT.2 t ht.1 x (hS H) e))
  have A : (∑ x∈T\S,w x)≤∑ _x∈T\S,w t :=
    Finset.sum_le_sum (fun x hx => hw.monotone (Finset.le_max' _ _ hx))
  have B : (∑ _x∈S\T,w t)<∑ x∈S\T,w x :=
    Finset.sum_lt_sum_of_nonempty HS (fun x hx => hw (order x hx))
  have C : (∑ _x∈T\S,w t)=(∑ _x∈S\T,w t) := by simp [E]
  have L := A.trans_lt (C ▸ B)
  have H₁ := Finset.sum_sdiff (s₁:=T∩S) (s₂:=T) (f:=w) Finset.inter_subset_left
  have H₂ := Finset.sum_sdiff (s₁:=T∩S) (s₂:=S) (f:=w) Finset.inter_subset_right
  have D₁ : T\(T∩S)=T\S := by ext x; simp
  have D₂ : S\(T∩S)=S\T := by ext x; simp
  rw [D₁] at H₁
  rw [D₂] at H₂
  rw [← H₁,← H₂]
  exact Nat.add_lt_add_right L _

#print axioms RelativeInitial.sum_lt_of_ne

#print axioms relativeInitial_exists

end HTTrees
