module

public import HTTrees.RefinedContinuedCut
public import HTTrees.ContinuedRankFourCuts

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic

theorem uniform_containing_card_le_choose {n k : ℕ} {S : Finset (Fin n)}
    (P : Finset (Finset (Fin n))) (hP : (P : Set (Finset (Fin n))).Sized k)
    (hS : ∀ A∈P,S⊆A) :
    P.card≤(n-S.card).choose (k-S.card) := by
  let f (A : Finset (Fin n)) := A\S
  have E : P.image f⊆(Sᶜ).powersetCard (k-S.card) := by
    intro T hT
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hT
    exact mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,
      by rw [show (f A).card=(A\S).card from rfl,card_sdiff_of_subset (hS A hA),hP hA]⟩
  have J : Set.InjOn f ↑P := by
    intro A a B b h
    exact (sdiff_union_of_subset (hS A a)).symm.trans
      ((congrArg (fun T => T∪S) h).trans (sdiff_union_of_subset (hS B b)))
  have K := card_le_card E
  rwa [card_image_of_injOn J,card_powersetCard,card_compl,Fintype.card_fin] at K

theorem continuedHeadLayer_mem_zero_of_lt_half {n k : ℕ} (hn : 0<n) (hk : k<n) {s : ℚ}
    (hs : s<1/2) {A : Finset (Fin n)} (hA : A∈continuedHeadLayer k s) :
    (⟨0,hn⟩ : Fin n)∈A := by
  by_contra h
  have F : 0∉toNatFace A := by
    intro H
    obtain ⟨i,hi,he⟩ := mem_map.mp H
    exact h (Fin.val_injective (show i.val=(⟨0,hn⟩ : Fin n).val from he) ▸ hi)
  have hc : faceCode (toNatFace A) 1=1 := by simp [faceCode_succ,F]
  have B := (faceCode_extension_bounds (toNatFace A) 1 (n-1)).1
  rw [hc,Nat.add_sub_of_le hn,one_mul] at B
  have B' : ((2:ℕ)^(n-1) : ℚ)≤(faceIndex A).val := by exact_mod_cast B
  have pow : (2:ℚ)^n=2*(2:ℚ)^(n-1) := by
    conv_lhs => rw [show n=n-1+1 by omega]
    rw [pow_succ,mul_comm]
  have H : (1/2:ℚ)≤faceLower A := by
    unfold faceLower
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast at B'
    rw [pow]
    linarith
  obtain ⟨a,u⟩ := mem_continuedHeadLayer.mp hA
  exact (not_lt_of_ge H) (((faceLower_lt_continuedHead (a.symm ▸ hk)).trans_le u).trans hs)

theorem continuedBadCount_opposed_before_half {k : ℕ} (hk : 3≤k) {s : ℚ} (hs : s<1/2) :
    continuedBadCount (n:=2*k+2) (k+1) 3 s≤(2*k-2).choose (k-3) := by
  let n := 2*k+2
  let p : Fin n := ⟨0,by dsimp [n]; omega⟩
  let S := insert p (lowerBlock n 3)ᶜ
  have hp : p∉(lowerBlock n 3)ᶜ := by
    apply notMem_compl.mpr
    simp [lowerBlock,p,n]
    omega
  have hS : S.card=4 := by rw [show S=insert p (lowerBlock n 3)ᶜ from rfl,
    card_insert_of_notMem hp, upperBlock_card (show 3≤n by dsimp [n]; omega)]
  have C := uniform_containing_card_le_choose (S:=S)
    ((continuedHeadLayer (n:=n) (k+1) s).filter (fun A => 3≤terminalRun A))
    (fun A ha => (mem_continuedHeadLayer.mp (mem_filter.mp ha).1).1)
    (fun A ha => insert_subset_iff.mpr ⟨continuedHeadLayer_mem_zero_of_lt_half
      p.isLt (by dsimp [n]; omega) hs (mem_filter.mp ha).1,
      (le_terminalRun_iff A (show 3≤n by dsimp [n]; omega)).mp (mem_filter.mp ha).2⟩)
  rw [hS,show n-4=2*k-2 by dsimp [n]; omega,show k+1-4=k-3 by omega] at C
  exact C

#print axioms continuedBadCount_opposed_before_half

end HTTrees
