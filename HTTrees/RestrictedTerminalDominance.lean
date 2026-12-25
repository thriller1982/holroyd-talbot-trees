module

public import HTTrees.RestrictedTerminalPrefix
public import HTTrees.LexTerminalWeights

@[expose] public section

namespace HTTrees

open Finset

variable {n : ℕ}

def terminalInterval (R W : Finset (Fin n)) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter (fun A => Rᶜ⊆A ∧ ¬Wᶜ⊆A)

def terminalIntervalBase (R W : Finset (Fin n)) (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (terminalInterval R W U).image (fun A => A∩R)

theorem terminalIntervalBase_subset_terminalBase (R W : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    terminalIntervalBase R W U⊆terminalBase R U := by
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  obtain ⟨hU,hR,_⟩ := mem_filter.mp hA
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hU,hR⟩,rfl⟩

theorem terminalIntervalBase_card (R W : Finset (Fin n)) (U : Finset (Finset (Fin n))) :
    (terminalIntervalBase R W U).card=(terminalInterval R W U).card := by
  unfold terminalIntervalBase
  apply card_image_of_injOn
  intro A hA B hB H
  have E (C : Finset (Fin n)) (h : Rᶜ⊆C) : C∩R∪Rᶜ=C := by
    ext x
    by_cases c : x∈R
    · simp [c]
    · have h' := h (mem_compl.mpr c)
      simp [c,h']
  change A∩R=B∩R at H
  rw [← E A (mem_filter.mp hA).2.1,← E B (mem_filter.mp hB).2.1,H]

theorem restrictedLexInitial_filter_eligible {B : Finset (Fin n)} {Q : Finset (Finset (Fin n))}
    {k : ℕ} (hQ : LexInitial Q k) :
    RestrictedLexInitial B (Q.filter (fun A => ¬B⊆A)) k := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact mem_lexEligible.mpr ⟨hQ.1 h,e⟩
  · intro x hx y hy hyx
    obtain ⟨hk,hn⟩ := mem_lexEligible.mp hy
    exact mem_filter.mpr ⟨hQ.2 x (mem_filter.mp hx).1 y hk hyx,hn⟩

lemma inter_compl_recombine (R X : Finset (Fin n)) (h : X⊆R) :
    (X∪Rᶜ)∩R=X := by
  ext x
  by_cases e : x∈R
  · simp [e]
  · have K : x∉X := fun hx => e (h hx)
    simp [e,K]

theorem lexInitial_terminal_interval_count_ge {R W : Finset (Fin n)} {U Q : Finset (Finset (Fin n))}
    {k : ℕ}
    (hR : ∀ x∈R,∀ y,y<x → y∈R)
    (hW : ∀ x∈W,∀ y,y<x → y∈W)
    (hWR : W⊆R) (hN : (R\W).Nonempty)
    (he : Rᶜ.card≤k) (hk : k≤n)
    (hU : (U : Set (Finset (Fin n))).Sized k)
    (hQ : LexInitial Q k)
    (hc : U.card≤(Q.filter (fun A => ¬Wᶜ⊆A)).card)
    (hclosed : boundedUpperLayer univ k (terminalBase R U)⊆U) :
    (terminalInterval R W U).card≤(terminalInterval R W Q).card := by
  classical
  let j := k-Rᶜ.card
  let Y := terminalIntervalBase R W U
  have hj : j≤k := Nat.sub_le ..
  have hY : Y⊆LexEligibleIn R (R\W) j := by
    intro x hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    obtain ⟨hAU,hAcomp,hAn⟩ := mem_filter.mp hA
    have heq : A\R=Rᶜ := Finset.Subset.antisymm
      (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
      (fun x hx => mem_sdiff.mpr ⟨hAcomp hx,mem_compl.mp hx⟩)
    have H := Finset.card_sdiff_add_card_inter (s:=A) (t:=R)
    rw [heq,hU hAU] at H
    refine mem_LexEligibleIn.mpr ⟨inter_subset_right,by dsimp [j]; omega,?_⟩
    intro E
    apply hAn
    intro x hx
    by_cases t : x∈R
    · exact (mem_inter.mp (E (mem_sdiff.mpr ⟨t,mem_compl.mp hx⟩))).1
    · exact hAcomp (mem_compl.mpr t)
  have hjR : j≤R.card := by
    have HR : R.card≤n := by simpa using Finset.card_le_univ R
    dsimp [j]
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  have hB (a : Fin n) (ha : a∈R\W) (b : Fin n) (hb : b∈R) (hab : a<b) : b∈R\W :=
    mem_sdiff.mpr ⟨hb,fun w => (mem_sdiff.mp ha).2 (hW b w a hab)⟩
  obtain ⟨Z,hcard,hZ,hmin⟩ := exists_restricted_local_lex_shadow_minimizer hjR sdiff_subset hB hY
  have hcount : (boundedUpperLayer univ k Z).card≤(boundedUpperLayer univ k Y).card := by
    apply boundedUpperLayer_card_le_of_split univ R k
    · intro A hA; simpa using (mem_LexEligibleIn.mp (hZ.1 hA)).1
    · intro A hA; simpa using (mem_LexEligibleIn.mp (hY hA)).1
    · intro q _; simpa using hmin q
  have Hclosed : boundedUpperLayer univ k Y⊆U := by
    intro x hx
    obtain ⟨hh,hk,y,hy,hyx⟩ := mem_boundedUpperLayer.mp hx
    exact hclosed (mem_boundedUpperLayer.mpr ⟨hh,hk,y,terminalIntervalBase_subset_terminalBase _ _ _ hy,hyx⟩)
  have HZ := restrictedLexInitial_boundedUpperLayer hR hWR hW hN he (show j=k-Rᶜ.card from rfl) hZ
  have hsub : boundedUpperLayer univ k Z⊆Q.filter (fun A => ¬Wᶜ⊆A) :=
    restrictedLexInitial_subset_of_card_le hk HZ (restrictedLexInitial_filter_eligible hQ)
      (hcount.trans ((card_le_card Hclosed).trans hc))
  have ZQ : Z⊆terminalIntervalBase R W Q := by
    intro x hx
    obtain ⟨xR,xcard,_⟩ := mem_LexEligibleIn.mp (hZ.1 hx)
    have dx : Disjoint x Rᶜ :=
      disjoint_left.mpr fun y hy h => (mem_compl.mp h) (xR hy)
    have comp : x∪Rᶜ∈boundedUpperLayer univ k Z := by
      refine mem_boundedUpperLayer.mpr ⟨subset_univ _,?_,x,hx,subset_union_left⟩
      rw [card_union_of_disjoint dx,xcard]
      dsimp [j]
      omega
    obtain ⟨hq,hN⟩ := mem_filter.mp (hsub comp)
    exact mem_image.mpr ⟨x∪Rᶜ,mem_filter.mpr ⟨hq,subset_union_right,hN⟩,inter_compl_recombine R x xR⟩
  rw [← terminalIntervalBase_card R W U,← terminalIntervalBase_card R W Q,← hcard]
  exact card_le_card ZQ

theorem lexInitial_raises_final_run_interval_count {U Q : Finset (Finset (Fin n))} {k t s : ℕ}
    (hts : t<s) (ht : t≤k) (hs : s≤n) (hk : k≤n) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace)) (hQ : LexInitial Q k)
    (hc : U.card≤(Q.filter (fun A => ¬(lowerBlock n s)ᶜ⊆A)).card) :
    (terminalInterval (lowerBlock n t) (lowerBlock n s) U).card≤
      (terminalInterval (lowerBlock n t) (lowerBlock n s) Q).card := by
  have S : lowerBlock n s⊆lowerBlock n t := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by have H := (mem_filter.mp hx).2; omega⟩
  have R : (lowerBlock n t\lowerBlock n s).Nonempty := by
    have T : n-s<n := by omega
    refine ⟨⟨n-s,T⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by change n-s<n-t; omega⟩,?_⟩⟩
    intro hh
    exact (Nat.not_lt_of_ge le_rfl) (mem_filter.mp hh).2
  exact lexInitial_terminal_interval_count_ge (lowerBlock_initial n t) (lowerBlock_initial n s)
    S R (by rwa [upperBlock_card (by omega)]) hk hU hQ hc
    (terminalBase_completion_subset_of_shifted (by omega) hU hShift)

#print axioms lexInitial_raises_final_run_interval_count

end HTTrees
