module

public import HTTrees.LeafFamilyCompression
public import HTTrees.GraphFacts

@[expose] public section

namespace HTTrees

variable {V : Type} [LinearOrder V] [Fintype V]

def LeafAt (G : SimpleGraph V) (y p : V) : Prop :=
  G.Adj y p ∧ ∀ x,G.Adj y x → x=p

def LowDegree (G : SimpleGraph V) (y : V) : Prop :=
  ¬∃ x z,x≠z ∧ G.Adj y x ∧ G.Adj y z

theorem leafAt_lowDegree {G : SimpleGraph V} {y p : V} (h : LeafAt G y p) :
    LowDegree G y := by
  rintro ⟨x,z,hxz,hx,hz⟩
  exact hxz ((h.2 x hx).trans (h.2 z hz).symm)

theorem lowDegree_has_leafAt {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2  ≤  Fintype.card V) {y : V} (hy : LowDegree G y) :
    ∃ p,LeafAt G y p := by
  classical
  have H : ∃ z : V,z≠y := by
    by_contra h
    have hu : (Finset.univ : Finset V)⊆{y} := by
      intro z _
      exact Finset.mem_singleton.mpr (by by_contra hn; exact h ⟨z,hn⟩)
    have E := Finset.card_le_card hu
    simp only [Finset.card_univ,Finset.card_singleton] at E
    omega
  obtain ⟨z,hz⟩ := H
  obtain ⟨w⟩ := hG.preconnected y z
  have H : ∃ p,G.Adj y p := by
    cases w with
    | nil => exact False.elim (hz rfl)
    | cons h w => exact ⟨_,h⟩
  obtain ⟨p,hp⟩ := H
  exact ⟨p,hp,fun x hx => by by_contra he; exact hy ⟨x,p,he,hx,hp⟩⟩

theorem leafAt_not_reciprocal {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) {y p : V} (hy : LeafAt G y p) :
    ¬LeafAt G p y := by
  intro hp
  have H {a b : V} (w : G.Walk a b) (ha : a=y ∨ a=p) : b=y ∨ b=p := by
    induction w with
    | nil => exact ha
    | @cons a x b ax w ih =>
      apply ih
      rcases ha with rfl|rfl
      · exact Or.inr (hy.2 x ax)
      · exact Or.inl (hp.2 x ax)
  have E : (Finset.univ : Finset V)⊆{y,p} := by
    intro x _
    obtain ⟨w⟩ := hG.preconnected y x
    exact Finset.mem_insert.mpr ((H w (Or.inl rfl)).imp id Finset.mem_singleton.mpr)
  have hc := Finset.card_le_card E
  rw [Finset.card_univ,Finset.card_pair hy.1.ne] at hc
  omega

noncomputable def lowDegreeSet (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (LowDegree G)

@[simp] theorem mem_lowDegreeSet {G : SimpleGraph V} {y : V} :
    y∈lowDegreeSet G ↔ LowDegree G y := by classical simp [lowDegreeSet]

theorem lowDegreeSet_independent {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) : Independent G (lowDegreeSet G) := by
  intro y hy p hp _ hadj
  have hy' := mem_lowDegreeSet.mp hy
  have hp' := mem_lowDegreeSet.mp hp
  exact leafAt_not_reciprocal hG hn
    ⟨hadj,fun x hx => by by_contra H; exact hy' ⟨x,p,H,hx,hadj⟩⟩
    ⟨hadj.symm,fun x hx => by by_contra H; exact hp' ⟨x,y,H,hx,hadj.symm⟩⟩

noncomputable def supportVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun p => ∃ y,LeafAt G y p)

@[simp] theorem mem_supportVertices {G : SimpleGraph V} {p : V} :
    p∈supportVertices G ↔ ∃ y,LeafAt G y p := by classical simp [supportVertices]

theorem leaf_pairs_disjoint {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) {p q y z : V} (hpq : p≠q)
    (hy : LeafAt G y p) (hz : LeafAt G z q) : PairDisjoint (p,y) (q,z) := by
  have hpz : p≠z := by
    intro E
    subst z
    have H := hz.2 y hy.1.symm
    subst y
    exact leafAt_not_reciprocal hG hn hy hz
  have hyq : y≠q := by
    intro E
    subst q
    have H := hy.2 z hz.1.symm
    subst z
    exact leafAt_not_reciprocal hG hn hy hz
  refine ⟨hpq,hpz,hyq,?_⟩
  intro E
  change y=z at E
  subst z
  exact hpq (hy.2 q hz.1).symm

theorem tree_compress_all_leaf_supports {G : SimpleGraph V} (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) {F : Finset (Finset V)} {r : ℕ}
    (hF : UniformIndependent G r F) (hI : Intersecting F) :
    ∃ T : Finset (Finset V), T.card=F.card ∧ UniformIndependent G r T ∧ Intersecting T ∧
      ∀ p∈supportVertices G, ∃ y,LeafAt G y p ∧ LeafStable T p y := by
  classical
  let R := supportVertices G
  let w (p : R) : V := Classical.choose (mem_supportVertices.mp p.property)
  have hw (p : R) : LeafAt G (w p) p := Classical.choose_spec (mem_supportVertices.mp p.property)
  let l := R.attach.toList
  let f (p : R) : V×V := (p.val,w p)
  have hl : (l.map f).Pairwise PairDisjoint := by
    rw [List.pairwise_map]
    have hN : l.Nodup := Finset.nodup_toList _
    apply hN.imp
    intro a b hab
    exact leaf_pairs_disjoint hG hn (fun h => hab (Subtype.ext h)) (hw a) (hw b)
  have hL (t : V×V) (ht : t∈l.map f) (x : V) (hx : G.Adj t.2 x) : x=t.1 := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact (hw p).2 x hx
  obtain ⟨hC,hT,hI',hStable⟩ := compressLeafList_spec hF hI (l.map f) hl hL
  refine ⟨compressLeafList (l.map f) F,hC,hT,hI',?_⟩
  intro p hp
  let p' : R := ⟨p,hp⟩
  have hmem : p'∈l := Finset.mem_toList.mpr (Finset.mem_attach _ _)
  exact ⟨w p',hw p',hStable (f p') (List.mem_map.mpr ⟨p',hmem,rfl⟩)⟩

#print axioms lowDegreeSet_independent
#print axioms tree_compress_all_leaf_supports

end HTTrees
