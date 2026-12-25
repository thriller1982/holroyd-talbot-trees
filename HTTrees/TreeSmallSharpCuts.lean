module

public import HTTrees.TreeSmallNearTransition
public import HTTrees.TransitionRefinedBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

noncomputable def smallRefinedBudget (k I : ℕ) : ℚ :=
  if k=2 then (if I=2 then 2 else 17)
  else ((if I=2 then (2*k).choose (k-2) else (2*k+2).choose k : ℕ) : ℚ)+
            ((2*k-2).choose (k-3) : ℚ)+2

theorem smallRefinedBudget_nonneg (k I : ℕ) : 0≤smallRefinedBudget k I := by
  unfold smallRefinedBudget
  split <;> split <;> positivity

theorem continuedBadCount_self_le {k I : ℕ} (s : ℚ) :
    continuedBadCount (n:=2*k+2) k I s≤(2*k+2).choose k := by
  have E := continuedBadCount_le_choose (n:=2*k+2) (k:=k) (I:=I) (by omega) s
  by_cases h : I≤k
  · rw [if_pos h] at E
    have H := choose_le_add_both (2*k+2-I) (k-I) I
    rw [Nat.sub_add_cancel (h.trans (by omega)),Nat.sub_add_cancel h] at H
    exact E.trans H
  · rw [if_neg h] at E
    exact E.trans (Nat.zero_le _)

theorem smallRefinedError_both_le_common {k I J : ℕ} (hJ : 0<J) {s x y : ℚ}
    (h : RefinedNearError (continuedBadCount (n:=2*k+2) k I s)
      (continuedBadCount (n:=2*k+2) (k+1) J (1-s)) x y) :
    max 0 x≤smallNearError k ∧ max 0 y≤smallNearError k := by
  have E : (continuedBadCount (n:=2*k+2) k I s : ℚ)≤(2*k+2).choose k := by
    exact_mod_cast continuedBadCount_self_le (k:=k) (I:=I) s
  have F : (continuedBadCount (n:=2*k+2) (k+1) J (1-s) : ℚ)≤(2*k+2).choose k := by
    exact_mod_cast continuedBadCount_opposed_le (k:=k) hJ (1-s)
  obtain ⟨X,Y⟩ := refinedNearError_individual h (add_le_add E (le_refl 1)) (add_le_add F (le_refl 1))
  have N : 0≤smallNearError k := by unfold smallNearError; positivity
  exact ⟨max_le N X,max_le N Y⟩

theorem smallRefinedError_late_le_budget {k I : ℕ} (hk : 2≤k) (hI : I=0 ∨ I=2)
    {s x y : ℚ} (hs : 2/3≤s) (hs1 : s≤1) (htop : s=1 → x≤0)
    (h : RefinedNearError (continuedBadCount (n:=2*k+2) k I s)
      (continuedBadCount (n:=2*k+2) (k+1) (if k=2 then 2 else 3) (1-s)) x y) :
    max 0 x+max 0 y≤smallRefinedBudget k I := by
  by_cases k2 : k=2
  · subst k
    rcases hI with rfl | rfl
    · exact smallRefinedError_rank_four_late_low hs h
    · exact smallRefinedError_rank_four_late_high hs hs1 htop h
  · rw [smallRefinedBudget,if_neg k2]
    exact smallRefinedError_rank_ge_five_late (by omega) hI hs
      (by simpa only [if_neg k2] using h)

theorem smallRefinedError_early_le_budget_or_fallback {n k I : ℕ} (hk : 2≤k) (hI : I=0 ∨ I=2)
    (A : ExteriorAmbient n) (hn : 2*k+2≤n) (hd : A.HasDepth (2*k+2))
    (h4 : k=2 → I=2 → coeff 0 (A.normalization (2*k+2))=1 ∧ 4≤coeff 1 (A.normalization (2*k+2)))
    {s x y : ℚ} (hs : s<2/3)
    (h : RefinedNearError (continuedBadCount (n:=2*k+2) k I s)
      (continuedBadCount (n:=2*k+2) (k+1) (if k=2 then 2 else 3) (1-s))
      (x-A.atomicCutMass (k+1) (k+1) s) y) :
    max 0 (x-A.atomicCutMass (k+1) (k+1) s)≤smallRefinedBudget k I ∨
      x≤A.atomicCutMass (k+1) (k+1) (2/3) := by
  rcases hI with rfl | rfl
  · left
    have H := (smallRefinedError_both_le_common (show 0<(if k=2 then 2 else 3) by split <;> omega) h).1
    apply H.trans
    unfold smallNearError smallRefinedBudget
    split
    · subst k; norm_num [Nat.choose]
    · rw [if_neg (by decide : (0:ℕ)≠2)]
      have NN : (0:ℚ)≤((2*k-2).choose (k-3) : ℚ) := by positivity
      linarith only [NN]
  · by_cases k2 : k=2
    · subst k
      rcases le_or_gt s (1/2) with H|H
      · right
        obtain ⟨Z,O⟩ := h4 rfl rfl
        have K := (smallRefinedError_rank_four_individual h).1
        exact A.rankThree_fallback_cut hn hd Z O H (by linarith only [K])
      · left
        have K := (smallRefinedError_rank_four_middle H (by linarith) h).1
        exact max_le (by norm_num [smallRefinedBudget]) (by
          change x-A.atomicCutMass 3 3 s≤2
          linarith only [K])
    · left
      have H : RefinedNearError (continuedBadCount (n:=2*k+2) k 2 s)
          (continuedBadCount (n:=2*k+2) (k+1) 3 (1-s))
          (x-A.atomicCutMass (k+1) (k+1) s) y := by simpa only [if_neg k2] using h
      have K := (smallRefinedError_rank_ge_five_individual (k:=k) (by omega) H).1
      apply max_le (smallRefinedBudget_nonneg _ _) (K.trans ?_)
      unfold smallRefinedBudget
      rw [if_neg k2,if_pos rfl]
      have NN : (0:ℚ)≤((2*k-2).choose (k-3) : ℚ) := by positivity
      linarith only [NN]

theorem ExteriorAmbient.forestKernel_sup_hasEmpty {n : ℕ} (A : ExteriorAmbient n)
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (a : Fin n→ℚ) :
    (∅ : Finset ℕ)∈covectorGradedFaces (A.sup (ExteriorAmbient.forestKernel G D a)).extended := by
  let B := ExteriorAmbient.forestKernel G D a
  let T := A.sup B
  have R := ExteriorAmbient.forestKernel_hasEmpty G D a
  rw [covectorGradedFaces_eq_rational B.rational B.extended B.scalar] at R
  rw [covectorGradedFaces_eq_rational T.rational T.extended T.scalar]
  apply rationalGradedFaces_mono _ R
  apply iSup_le
  intro i
  exact (le_sup_right : B.rational.piece i≤A.rational.piece i⊔B.rational.piece i).trans
    (le_iSup (fun i => T.rational.piece i) i)

#print axioms smallRefinedError_early_le_budget_or_fallback

end HTTrees.Exterior
