module

public import HTTrees.EligibleExceptionFinish

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {n : ℕ}

theorem eligible_fixed_family_minimizer {B : Finset (Fin (n+1))} {F : Finset (Finset (Fin (n+1)))}
    {s : ℕ} (hs : 0<s) (hn : s+1≤n)
    (hB : BlockInitial univ B) (hLast : Fin.last n∉B)
    (hF : F⊆eligibleSets univ B (s+1))
    (hShift : ∀ a∈(univ : Finset (Fin (n+1))),∀ b,a<b → IsCompressed {a} {b} F)
    (hFix : ∀ a∈B, EligibleSectionsFixed univ B F (s+1) a)
    (hMax : EligibleSectionsFixed univ B F (s+1) (Fin.last n)) :
    ∃ P, ColexRelativeInitial (eligibleSets univ B (s+1)) P ∧ P.card=F.card ∧
      (shadow P).card≤(shadow F).card := by
  classical
  by_cases h : ColexRelativeInitial (eligibleSets univ B (s+1)) F
  · exact ⟨F,h,rfl,le_rfl⟩
  have H := hF
  unfold ColexRelativeInitial at h
  push Not at h
  obtain ⟨Y,hY,X,hX,leXY,notX⟩ := h H
  have ltXY : toColex X<toColex Y := lt_of_le_of_ne leXY (fun e => notX (toColex_inj.mp e ▸ hY))
  obtain ⟨aY,aX⟩ := eligible_reversed_pair_split_top (fun z _ => Fin.le_last z) hF hMax hY hX notX ltXY
  let p : Fin (n+1) := ⟨s,by omega⟩
  let d : Fin (n+1) := 0
  let A := eligibleTopAnchor p
  have dp : d<p := by change 0<s; exact hs
  have pa : p<Fin.last n := by change s<n; omega
  have da := dp.trans pa
  have aA : Fin.last n∈A := Finset.mem_insert_self _ _
  have Ad : d∈A := Finset.mem_insert_of_mem (Finset.mem_Iio.mpr dp)
  have AL (z : Fin (n+1)) (_ : z∈(univ : Finset (Fin (n+1)))) (hz : z<p) : z∈A :=
    Finset.mem_insert_of_mem (Finset.mem_Iio.mpr hz)
  have pA : p∉A := by simp [A,eligibleTopAnchor,pa.ne]
  have dB : d∈B := by
    obtain ⟨b,hb⟩ := (mem_filter.mp hX).2
    have H := (mem_inter.mp hb).2
    have L : d≤b := Fin.zero_le _
    rcases L.eq_or_lt with E|E
    · exact E.symm ▸ H
    · exact hB.2 b H d (mem_univ _) E
  have AE : A∈eligibleSets univ B (s+1) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,eligibleTopAnchor_card p pa⟩,
      ⟨d,mem_inter.mpr ⟨Ad,dB⟩⟩⟩
  have YC := (mem_powersetCard.mp (mem_filter.mp (hF hY)).1).2
  have AF : A∈F := by
    rcases (eligibleTopAnchor_minimum pa aY YC).eq_or_lt with e|e
    · change eligibleTopAnchor p ∈ F
      rw [toColex_inj.mp e]
      exact hY
    · exact hMax Y hY A AE e (iff_of_true aY aA)
  have pB : p∈B := by
    by_contra hp
    obtain ⟨w,hw⟩ := (mem_filter.mp hX).2
    obtain ⟨wX,wB⟩ := mem_inter.mp hw
    have wp : w<p := by
      by_contra! L
      rcases L.eq_or_lt with e|e
      · exact hp (e.symm ▸ wB)
      · exact hp (hB.2 w wB p (mem_univ _) e)
    exact (eligible_missing_excludes_anchor_block (fun z _ => Fin.le_last z) hFix AF aA hX notX aX
      w wB).mp (AL _ (mem_univ _) wp) wX
  have lowB (z : Fin (n+1)) (_ : z∈(univ : Finset (Fin (n+1)))) (hz : z<p) : z∈B :=
    hB.2 p pB z (mem_univ _) hz
  have XP := eligible_missing_has_first_position (fun z _ => Fin.le_last z) pa pB lowB hFix AF aA AL pA hX notX aX
  have xLower : X∈eligibleSets (univ.erase (Fin.last n)) B (s+1) := by
    obtain ⟨H,K⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp H).2⟩,K⟩
    exact fun z hz => mem_erase.mpr ⟨fun e => aX (e ▸ hz),mem_univ _⟩
  have bD : B⊆(univ : Finset (Fin (n+1))).erase (Fin.last n) :=
    fun z hz => mem_erase.mpr ⟨fun e => hLast (e ▸ hz),mem_univ _⟩
  have b₂ : 2≤B.card := by
    have E : ({d,p} : Finset (Fin (n+1)))⊆B := insert_subset_iff.mpr ⟨dB,singleton_subset_iff.mpr pB⟩
    have K := card_le_card E
    simpa [dp.ne] using K
  have Dsize : s+1+1≤((univ : Finset (Fin (n+1))).erase (Fin.last n)).card := by
    have hdis : Disjoint (Iio p) X := disjoint_left.mpr
      fun t ht hx => (not_lt_of_ge (XP.2 t hx)) (mem_Iio.mp ht)
    have S : Iio p∪X⊆(univ : Finset (Fin (n+1))).erase (Fin.last n) := by
      apply union_subset
      · exact fun z hz => mem_erase.mpr ⟨fun e => (not_lt_of_ge pa.le) (e ▸ mem_Iio.mp hz),mem_univ _⟩
      · exact (mem_powersetCard.mp (mem_filter.mp xLower).1).1
    have W := card_le_card S
    rw [card_union_of_disjoint hdis,Fin.card_Iio,(mem_powersetCard.mp (mem_filter.mp hX).1).2] at W
    change s+(s+1)≤_ at W
    omega
  apply eligible_exception_finish hF bD b₂ Dsize aA AF xLower notX
  · intro T hT Ta
    exact eligible_present_at_top_unique hF (fun z _ => Fin.le_last z) pB (mem_univ _) pa
      (hFix p pB) hShift AF aA hT Ta AL hX notX aX XP.1
  · intro T hT h
    obtain ⟨TP,TB⟩ := mem_filter.mp hT
    obtain ⟨TD,TC⟩ := mem_powersetCard.mp TP
    have TE : T∈eligibleSets univ B (s+1) := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,TC⟩,TB⟩
    have Ta : Fin.last n∉T := fun e => notMem_erase _ _ (TD e)
    have Tshape := eligible_missing_has_first_position (fun z _ => Fin.le_last z) pa pB lowB hFix AF aA AL pA TE h Ta
    exact eligible_missing_omitting_top_unique (fun z _ => Fin.le_last z) da dp (mem_univ _) dB
      hFix hMax AF aA Ad TE hX h notX Ta aX Tshape.1 XP.1 Tshape.2 XP.2

#print axioms eligible_fixed_family_minimizer

end HTTrees
