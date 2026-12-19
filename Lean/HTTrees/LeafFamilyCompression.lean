module

public import HTTrees.Deletion
public import HTTrees.Statement

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

def leafReplace (p y : V) (A : Finset V) : Finset V := insert y (A.erase p)

def leafMoveEligible (p y : V) (A : Finset V) : Prop := p∈A ∧ y∉A

instance (p y : V) (A : Finset V) : Decidable (leafMoveEligible p y A) := by
  unfold leafMoveEligible
  infer_instance

def leafCompressOne (F : Finset (Finset V)) (p y : V) (A : Finset V) : Finset V :=
  if leafMoveEligible p y A ∧ leafReplace p y A∉F then leafReplace p y A else A

def leafCompress (F : Finset (Finset V)) (p y : V) : Finset (Finset V) :=
  F.image (leafCompressOne F p y)

def LeafStable (F : Finset (Finset V)) (p y : V) : Prop :=
  ∀ A∈F, leafMoveEligible p y A → leafReplace p y A∈F

theorem leafReplace_has_leaf (p y : V) (A : Finset V) : y∈leafReplace p y A :=
  Finset.mem_insert_self _ _

theorem leafReplace_not_support {p y : V} (h : p≠y) (A : Finset V) : p∉leafReplace p y A := by
  simp [leafReplace,h]

theorem leafReplace_inverse {p y : V} {A : Finset V} (h : leafMoveEligible p y A) :
    leafReplace y p (leafReplace p y A)=A := by
  unfold leafReplace
  rw [Finset.erase_insert (fun h' => h.2 (Finset.mem_erase.mp h').2),Finset.insert_erase h.1]

theorem leafReplace_card {p y : V} {A : Finset V} (h : leafMoveEligible p y A) :
    (leafReplace p y A).card=A.card := by
  unfold leafReplace
  rw [Finset.card_insert_of_notMem (fun hy => h.2 (Finset.mem_erase.mp hy).2),Finset.card_erase_of_mem h.1]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p,h.1⟩)

theorem leafReplace_independent {G : SimpleGraph V} {p y : V} {A : Finset V}
    (hLeaf : ∀ x, G.Adj y x → x=p) (hA : Independent G A) :
    Independent G (leafReplace p y A) := by
  apply independent_insert_iff.mpr
  refine ⟨hA.mono (Finset.erase_subset _ _),fun x hx h => ?_⟩
  exact (Finset.mem_erase.mp hx).1 (hLeaf x h)

theorem leafCompressOne_injOn (F : Finset (Finset V)) (p y : V) :
    Set.InjOn (leafCompressOne F p y) (↑F : Set (Finset V)) := by
  intro A hA B hB E
  unfold leafCompressOne at E
  split at E
  · rename_i h
    split at E
    · rename_i h'
      have HE := congrArg (leafReplace y p) E
      rwa [leafReplace_inverse h.1,leafReplace_inverse h'.1] at HE
    · exact False.elim (h.2 (E.symm ▸ hB))
  · split at E
    · rename_i h'
      exact False.elim (h'.2 (E ▸ hA))
    · exact E

theorem leafCompress_card (F : Finset (Finset V)) (p y : V) :
    (leafCompress F p y).card=F.card :=
  Finset.card_image_of_injOn (leafCompressOne_injOn F p y)

theorem leafCompress_uniform {G : SimpleGraph V} {r : ℕ} {F : Finset (Finset V)}
    (hF : UniformIndependent G r F) {p y : V} (hLeaf : ∀ x,G.Adj y x → x=p) :
    UniformIndependent G r (leafCompress F p y) := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  unfold leafCompressOne
  split
  · rename_i h
    exact ⟨(leafReplace_card h.1).trans (hF A hA).1,leafReplace_independent hLeaf (hF A hA).2⟩
  · exact hF A hA

private theorem intersection_of_moved_unchanged {F : Finset (Finset V)} (hi : Intersecting F)
    {p y : V} {A B : Finset V} (hA : A∈F) (hB : B∈F)
    (hm : leafMoveEligible p y A ∧ leafReplace p y A∉F)
    (hB' : ¬(leafMoveEligible p y B ∧ leafReplace p y B∉F)) :
    ∃ x∈leafReplace p y A, x∈B := by
  by_contra hn
  have hyB : y∉B := fun hy => hn ⟨y,leafReplace_has_leaf p y A,hy⟩
  have hAB : A≠B := fun e => hB' (e ▸ hm)
  obtain ⟨x,hxA,hxB⟩ := hi A hA B hB hAB
  have hx : x=p := by
    by_contra h
    exact hn ⟨x,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,hxA⟩),hxB⟩
  have hBm : leafMoveEligible p y B := ⟨hx ▸ hxB,hyB⟩
  have hBF : leafReplace p y B∈F := by
    by_contra h
    exact hB' ⟨hBm,h⟩
  have hAB' : A≠leafReplace p y B := fun he => hm.1.2 (he.symm ▸ leafReplace_has_leaf p y B)
  obtain ⟨z,hzA,hzB⟩ := hi A hA _ hBF hAB'
  rcases Finset.mem_insert.mp hzB with h | h
  · exact hm.1.2 (h ▸ hzA)
  · obtain ⟨hzp,hzB⟩ := Finset.mem_erase.mp h
    exact hn ⟨z,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzp,hzA⟩),hzB⟩

theorem leafCompress_intersecting {F : Finset (Finset V)} (hi : Intersecting F) (p y : V) :
    Intersecting (leafCompress F p y) := by
  intro A hA B hB hne
  obtain ⟨A,hAF,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B,hBF,rfl⟩ := Finset.mem_image.mp hB
  by_cases h : leafMoveEligible p y A ∧ leafReplace p y A∉F <;>
    by_cases h' : leafMoveEligible p y B ∧ leafReplace p y B∉F
  · simp only [leafCompressOne,ite_eq_left h,ite_eq_left h'] at hne ⊢
    exact ⟨y,leafReplace_has_leaf p y A,leafReplace_has_leaf p y B⟩
  · simp only [leafCompressOne,ite_eq_left h,ite_eq_right h'] at hne ⊢
    exact intersection_of_moved_unchanged hi hAF hBF h h'
  · simp only [leafCompressOne,ite_eq_right h,ite_eq_left h'] at hne ⊢
    obtain ⟨z,hzB,hzA⟩ := intersection_of_moved_unchanged hi hBF hAF h' h
    exact ⟨z,hzA,hzB⟩
  · simp only [leafCompressOne,ite_eq_right h,ite_eq_right h'] at hne ⊢
    exact hi A hAF B hBF hne

theorem leafCompress_stable (F : Finset (Finset V)) (p y : V) :
    LeafStable (leafCompress F p y) p y := by
  intro B hB hB'
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  by_cases h : leafMoveEligible p y A ∧ leafReplace p y A∉F
  · rw [leafCompressOne,ite_eq_left h] at hB'
    exact False.elim (hB'.2 (leafReplace_has_leaf p y A))
  · rw [leafCompressOne,ite_eq_right h] at hB' ⊢
    have H : leafReplace p y A∈F := by
      by_contra h'
      exact h ⟨hB',h'⟩
    have h' : ¬leafMoveEligible p y (leafReplace p y A) := fun h =>
      h.2 (leafReplace_has_leaf p y A)
    exact Finset.mem_image.mpr ⟨leafReplace p y A,H,ite_eq_right (fun h => h' h.1)⟩

theorem leafReplace_mem_other {p y x : V} (hxp : x≠p) (hxy : x≠y) (A : Finset V) :
    x∈leafReplace p y A ↔ x∈A := by simp [leafReplace,hxp,hxy]

theorem leafReplace_comm {p y q z : V}
    (_hpq : p≠q) (hpz : p≠z) (hyq : y≠q) (hyz : y≠z) (A : Finset V) :
    leafReplace p y (leafReplace q z A)=leafReplace q z (leafReplace p y A) := by
  ext x
  by_cases hx : x=y <;> by_cases hz : x=z <;>
    simp_all [leafReplace,Ne.symm]; tauto

theorem leafReplace_eligible_comm {p y q z : V}
    (hpq : p≠q) (hpz : p≠z) (hyq : y≠q) (hyz : y≠z) (A : Finset V) :
    leafMoveEligible p y (leafReplace q z A) ↔ leafMoveEligible p y A := by
  unfold leafMoveEligible
  rw [leafReplace_mem_other hpq hpz,leafReplace_mem_other hyq hyz]

/-- A compression on a disjoint pair preserves stability of an
earlier compression. -/
theorem leafCompress_preserves_stable {F : Finset (Finset V)} {p y q z : V}
    (hF : LeafStable F p y)
    (hpq : p≠q) (hpz : p≠z) (hyq : y≠q) (hyz : y≠z) :
    LeafStable (leafCompress F q z) p y := by
  intro B hB hE
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  have E : leafMoveEligible p y (leafReplace q z A) ↔ leafMoveEligible p y A :=
    leafReplace_eligible_comm hpq hpz hyq hyz A
  have E' : leafMoveEligible q z (leafReplace p y A) ↔ leafMoveEligible q z A :=
    leafReplace_eligible_comm hpq.symm hyq.symm hpz.symm hyz.symm A
  have HE := leafReplace_comm hpq hpz hyq hyz A
  by_cases h : leafMoveEligible q z A ∧ leafReplace q z A∉F
  · rw [leafCompressOne,ite_eq_left h] at hE ⊢
    rw [HE]
    have hAF : leafReplace p y A∈F := hF A hA (E.mp hE)
    have h'A : leafMoveEligible q z (leafReplace p y A) := E'.mpr h.1
    by_cases h' : leafReplace q z (leafReplace p y A)∈F
    · exact Finset.mem_image.mpr ⟨_,h',ite_eq_right (fun HH =>
        HH.1.2 (leafReplace_has_leaf q z _))⟩
    · exact Finset.mem_image.mpr ⟨_,hAF,ite_eq_left ⟨h'A,h'⟩⟩
  · rw [leafCompressOne,ite_eq_right h] at hE ⊢
    have HAF := hF A hA hE
    refine Finset.mem_image.mpr ⟨_,HAF,ite_eq_right ?_⟩
    intro H
    have hA' : leafReplace q z A∈F := by
      by_contra hn
      exact h ⟨E'.mp H.1,hn⟩
    exact H.2 (HE ▸ hF _ hA' (E.mpr hE))

def PairDisjoint (a b : V×V) : Prop :=
  a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2

def compressLeafList : List (V×V) → Finset (Finset V) → Finset (Finset V)
  | [], F => F
  | t::ts, F => compressLeafList ts (leafCompress F t.1 t.2)

theorem compressLeafList_preserves_stable {F : Finset (Finset V)} {a : V×V}
    (l : List (V×V)) (h : ∀ b∈l, PairDisjoint a b) (hF : LeafStable F a.1 a.2) :
    LeafStable (compressLeafList l F) a.1 a.2 := by
  induction l generalizing F with
  | nil => exact hF
  | cons b l ih =>
    obtain ⟨hab₁,hab₂,hab₃,hab₄⟩ := h b List.mem_cons_self
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      (leafCompress_preserves_stable hF hab₁ hab₂ hab₃ hab₄)

theorem compressLeafList_spec {G : SimpleGraph V} {r : ℕ} {F : Finset (Finset V)}
    (hF : UniformIndependent G r F) (hi : Intersecting F)
    (l : List (V×V)) (hl : l.Pairwise PairDisjoint)
    (hLeaf : ∀ t∈l,∀ x,G.Adj t.2 x → x=t.1) :
    let F' := compressLeafList l F
    F'.card=F.card ∧ UniformIndependent G r F' ∧ Intersecting F' ∧
      ∀ t∈l,LeafStable F' t.1 t.2 := by
  induction l generalizing F with
  | nil => exact ⟨rfl,hF,hi,by simp⟩
  | cons t l ih =>
    obtain ⟨ht,hl'⟩ := List.pairwise_cons.mp hl
    have H := ih (leafCompress_uniform hF (hLeaf t List.mem_cons_self))
      (leafCompress_intersecting hi t.1 t.2) hl'
      (fun z hz => hLeaf z (List.mem_cons_of_mem _ hz))
    refine ⟨H.1.trans (leafCompress_card F t.1 t.2),H.2.1,H.2.2.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact compressLeafList_preserves_stable l ht (leafCompress_stable F z.1 z.2)
    · exact H.2.2.2 z hz

#print axioms leafCompress_card
#print axioms leafCompress_uniform
#print axioms leafCompress_intersecting
#print axioms leafCompress_stable
#print axioms leafCompress_preserves_stable
#print axioms compressLeafList_spec

end HTTrees
