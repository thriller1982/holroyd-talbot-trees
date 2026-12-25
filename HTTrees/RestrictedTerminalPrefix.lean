module

public import HTTrees.LexTerminalDominance
public import HTTrees.RestrictedLexLocalShadow

@[expose] public section

namespace HTTrees

open Finset

variable {n : ℕ}

theorem rankPrefix_in_lower_count {R A : Finset (Fin n)} {k j : ℕ}
    (hAk : A.card=k) (hJ : j=k-Rᶜ.card) :
    j≤(A∩R).card := by
  have E := card_sdiff_add_card_inter (s:=A) (t:=R)
  have H := card_le_card (show A\R⊆Rᶜ from fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
  omega

theorem lowerBlock_section_eq_prefix {R A S : Finset (Fin n)} {k j : ℕ}
    (hAk : A.card=k) (hJ : j=k-Rᶜ.card) (hA : Rᶜ⊆A)
    (hS : S⊆A) (hSR : S⊆R) (hc : S.card=j) : S=A∩R := by
  have hD : A\R=Rᶜ := by
    ext x
    exact ⟨fun h => mem_compl.mpr (mem_sdiff.mp h).2,
      fun h => mem_sdiff.mpr ⟨hA h,mem_compl.mp h⟩⟩
  have E := card_sdiff_add_card_inter (s:=A) (t:=R)
  rw [hD] at E
  exact eq_of_subset_of_card_le (subset_inter hS hSR) (by omega)

theorem rankPrefix_omit_finalBlock_iff {R W A S : Finset (Fin n)} {k j : ℕ}
    (hWR : W⊆R) (hW : ∀ x∈W,∀ y,y<x → y∈W)
    (hN : (R\W).Nonempty) (hAk : A.card=k)
    (hT : Rᶜ.card≤k) (hj : j=k-Rᶜ.card)
    (hS : IsRankPrefix S A j) (hSR : S⊆R) :
    ¬ Wᶜ⊆A ↔ ¬ (R\W)⊆S := by
  have r0 : R.Nonempty := hN.mono sdiff_subset
  let z := R.max' r0
  have zR : z∈R := max'_mem _ _
  have zw : z∉W := by
    intro hz
    obtain ⟨y,hy⟩ := hN
    obtain ⟨yR,yW⟩ := mem_sdiff.mp hy
    rcases (le_max' R y yR).eq_or_lt with e|e
    · exact yW (e.symm ▸ hz)
    · exact yW (hW z hz y e)
  constructor
  · intro hn H
    have zS := H (mem_sdiff.mpr ⟨zR,zw⟩)
    have E : A\S⊆Rᶜ := by
      intro y hy
      obtain ⟨yA,yS⟩ := mem_sdiff.mp hy
      have hyz : z<y := lt_of_not_ge (fun e => by
        rcases e.lt_or_eq with e|e
        · exact yS (hS.2.2 z zS y yA e)
        · exact yS (e.symm ▸ zS))
      exact mem_compl.mpr (fun yr => (not_lt_of_ge (le_max' R y yr)) hyz)
    have hE : A\S=Rᶜ := by
      apply eq_of_subset_of_card_le E
      rw [card_sdiff_of_subset hS.1,hAk,hS.2.1,hj]
      omega
    apply hn
    intro x hx
    by_cases h : x∈R
    · exact hS.1 (H (mem_sdiff.mpr ⟨h,mem_compl.mp hx⟩))
    · exact sdiff_subset (hE.symm ▸ mem_compl.mpr h)
  · intro hn H
    have Rfull : Rᶜ⊆A := fun x hx => H (mem_compl.mpr (fun h => (mem_compl.mp hx) (hWR h)))
    have eq := lowerBlock_section_eq_prefix hAk hj Rfull hS.1 hSR hS.2.1
    apply hn
    rw [eq]
    exact fun x hx => mem_inter.mpr ⟨H (mem_compl.mpr (mem_sdiff.mp hx).2),(mem_sdiff.mp hx).1⟩

theorem boundedUpperLayer_omits_finalBlock {R W : Finset (Fin n)} {Z : Finset (Finset (Fin n))}
    {k j : ℕ} (hWR : W⊆R) (hj : j=k-Rᶜ.card)
    (hZ : Z⊆LexEligibleIn R (R\W) j) :
    boundedUpperLayer univ k Z⊆lexEligible Wᶜ k := by
  intro A hA
  obtain ⟨_,hAk,C,hC,hCA⟩ := mem_boundedUpperLayer.mp hA
  obtain ⟨CR,Ck,CB⟩ := mem_LexEligibleIn.mp (hZ hC)
  refine mem_lexEligible.mpr ⟨hAk,?_⟩
  intro H
  have Rfull : Rᶜ⊆A := fun x hx => H (mem_compl.mpr (fun l => (mem_compl.mp hx) (hWR l)))
  have eq := lowerBlock_section_eq_prefix hAk hj Rfull hCA CR Ck
  rw [eq] at CB
  exact CB (fun x hx => mem_inter.mpr ⟨H (mem_compl.mpr (mem_sdiff.mp hx).2),(mem_sdiff.mp hx).1⟩)

theorem restrictedLexInitial_boundedUpperLayer {R W : Finset (Fin n)}
    {Z : Finset (Finset (Fin n))} {k j : ℕ}
    (hR : ∀ x∈R,∀ y,y<x → y∈R)
    (hWR : W⊆R) (hW : ∀ x∈W,∀ y,y<x → y∈W)
    (hN : (R\W).Nonempty) (hT : Rᶜ.card≤k) (hj : j=k-Rᶜ.card)
    (hZ : RestrictedLexInitialIn R (R\W) Z j) :
    RestrictedLexInitial Wᶜ (boundedUpperLayer univ k Z) k := by
  have he := boundedUpperLayer_omits_finalBlock hWR hj hZ.1
  refine ⟨he,?_⟩
  intro A hA B hB hBA
  obtain ⟨_,hAk,C,hC,hCA⟩ := mem_boundedUpperLayer.mp hA
  obtain ⟨hBk,hBn⟩ := mem_lexEligible.mp hB
  have jk : j≤k := hj ▸ Nat.sub_le ..
  obtain ⟨AP,hAP⟩ := exists_rankPrefix A (hAk.symm ▸ jk)
  obtain ⟨BP,hBP⟩ := exists_rankPrefix B (hBk.symm ▸ jk)
  have ar := rankPrefix_subset_initial hAP hR (rankPrefix_in_lower_count hAk hj)
  have br := rankPrefix_subset_initial hBP hR (rankPrefix_in_lower_count hBk hj)
  have AZ : AP∈LexEligibleIn R (R\W) j :=
    mem_LexEligibleIn.mpr ⟨ar,hAP.2.1,(rankPrefix_omit_finalBlock_iff hWR hW hN hAk hT hj hAP ar).mp
      (mem_lexEligible.mp (he hA)).2⟩
  have BZ : BP∈LexEligibleIn R (R\W) j :=
    mem_LexEligibleIn.mpr ⟨br,hBP.2.1,(rankPrefix_omit_finalBlock_iff hWR hW hN hBk hT hj hBP br).mp hBn⟩
  have HAP : AP∈Z := by
    rcases rankPrefix_is_lex_first hAP hCA (mem_LexEligibleIn.mp (hZ.1 hC)).2.1 with rfl|e
    · exact hC
    · exact hZ.2 C hC AP AZ e
  have HBP : BP∈Z := by
    rcases rankPrefix_lexEarlier_or_eq hAP hBP hBA with rfl|e
    · exact HAP
    · exact hZ.2 AP HAP BP BZ e
  exact mem_boundedUpperLayer.mpr ⟨subset_univ _,hBk,BP,HBP,hBP.1⟩

#print axioms restrictedLexInitial_boundedUpperLayer

end HTTrees
