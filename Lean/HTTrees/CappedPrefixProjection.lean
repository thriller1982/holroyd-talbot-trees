module

public import HTTrees.ShiftPrefix
public import HTTrees.ShiftedPrefixSeries

@[expose] public section

namespace HTTrees

/-- Prefix counts after forcing the final successes into the available
interval: use the original count unless the failure quota requires more. -/
def cappedPrefixCount (A : Finset ℕ) (b e : ℕ) : ℕ :=
  max (prefixCount A e) (e-b)

def cappedProjection (A : Finset ℕ) (k b : ℕ) : Finset ℕ :=
  (Finset.range (k+b)).filter (fun x => cappedPrefixCount A b x < cappedPrefixCount A b (x+1))

theorem prefixCount_succ_exact (A : Finset ℕ) (e : ℕ) :
    prefixCount A (e+1) = prefixCount A e + if e ∈ A then 1 else 0 := by
  by_cases he : e ∈ A
  · have H : A ∩ Finset.range (e+1) = insert e (A ∩ Finset.range e) := by
      ext x
      simp only [Finset.range_add_one,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨H,rfl | H'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨H,H'⟩
      · rintro (rfl | ⟨H,H'⟩)
        · exact ⟨he,Or.inl rfl⟩
        · exact ⟨H,Or.inr H'⟩
    rw [prefixCount,H,Finset.card_insert_of_notMem,ite_eq_left he]
    · rfl
    · simp
  · have H : A ∩ Finset.range (e+1) = A ∩ Finset.range e := by
      ext x
      simp only [Finset.range_add_one,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨H,rfl | H'⟩
        · exact False.elim (he H)
        · exact ⟨H,H'⟩
      · rintro ⟨H,H'⟩
        exact ⟨H,Or.inr H'⟩
    simp [prefixCount,H,he]

theorem cappedPrefixCount_step (A : Finset ℕ) (b e : ℕ) :
    cappedPrefixCount A b (e+1) =
      cappedPrefixCount A b e + if cappedPrefixCount A b e < cappedPrefixCount A b (e+1) then 1 else 0 := by
  unfold cappedPrefixCount
  rw [prefixCount_succ_exact]
  split <;> split <;> omega

theorem prefixCount_cappedProjection {A : Finset ℕ} {k b e : ℕ} (he : e ≤ k+b) :
    prefixCount (cappedProjection A k b) e = cappedPrefixCount A b e := by
  induction e with
  | zero => simp [prefixCount,cappedPrefixCount]
  | succ e ih =>
    rw [prefixCount_succ_exact,ih (by omega),cappedPrefixCount_step A b e]
    have H : e ∈ cappedProjection A k b ↔
      cappedPrefixCount A b e < cappedPrefixCount A b (e+1) := by
      simp [cappedProjection,show e < k+b by omega]
    simp only [H]

theorem cappedProjection_subset (A : Finset ℕ) (k b : ℕ) :
    cappedProjection A k b ⊆ Finset.range (k+b) := Finset.filter_subset _ _

theorem cappedProjection_card {A : Finset ℕ} {k : ℕ} (hA : A.card = k) (b : ℕ) :
    (cappedProjection A k b).card = k := by
  have H := prefixCount_cappedProjection (A:=A) (k:=k) (b:=b) (e:=k+b) le_rfl
  change ((cappedProjection A k b) ∩ Finset.range (k+b)).card =
    max (prefixCount A (k+b)) (k+b-b) at H
  have hP : prefixCount A (k+b) ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq hA
  rw [Finset.inter_eq_left.mpr (cappedProjection_subset A k b),Nat.add_sub_cancel,
    max_eq_right hP] at H
  exact H

theorem cappedProjection_dominates {A : Finset ℕ} {k : ℕ} (hA : A.card = k) (b : ℕ) :
    PrefixDominates (cappedProjection A k b) A := by
  intro e
  by_cases he : e ≤ k+b
  · rw [prefixCount_cappedProjection he]
    exact le_max_left _ _
  · unfold prefixCount
    rw [Finset.inter_eq_left.mpr
      ((cappedProjection_subset A k b).trans (Finset.range_subset_range.mpr (show k+b ≤ e by omega))),
      cappedProjection_card hA]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hA

/-- Among k-sets in the available interval to the left of A, this
projection is the rightmost in prefix dominance order. -/
theorem dominates_cappedProjection {A B : Finset ℕ} {k b : ℕ}
    (hA : A.card = k) (hB : B.card = k) (hBox : B ⊆ Finset.range (k+b))
    (hAB : PrefixDominates B A) : PrefixDominates B (cappedProjection A k b) := by
  intro e
  by_cases he : e ≤ k+b
  · rw [prefixCount_cappedProjection he]
    apply max_le (hAB e)
    have H := Finset.card_sdiff_add_card_inter (s:=Finset.range e) (t:=B)
    rw [Finset.inter_comm,Finset.card_range] at H
    have Hc : ((Finset.range e) \ B).card ≤ b := by
      have hh := Finset.card_le_card (Finset.sdiff_subset_sdiff_left B
        (Finset.range_subset_range.mpr he))
      rw [Finset.card_sdiff_of_subset hBox,Finset.card_range,hB,Nat.add_sub_cancel_left] at hh
      exact hh
    change e-b ≤ (B ∩ Finset.range e).card
    omega
  · have hInt : B ∩ Finset.range e = B :=
      Finset.inter_eq_left.mpr (hBox.trans (Finset.range_subset_range.mpr (by omega)))
    have HH : prefixCount B e = k := by rw [prefixCount,hInt,hB]
    rw [HH]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (cappedProjection_card hA b)

theorem missingPrefix_card (A : Finset ℕ) (e : ℕ) :
    (Finset.range e \ A).card = e-prefixCount A e := by
  have H := Finset.card_sdiff_add_card_inter (s:=Finset.range e) (t:=A)
  rw [Finset.card_range,Finset.inter_comm] at H
  change _ + prefixCount A e = e at H
  omega

theorem missingPrefix_mono (A : Finset ℕ) : Monotone (fun e => e-prefixCount A e) := by
  intro i j hij
  change i-prefixCount A i ≤ j-prefixCount A j
  rw [← missingPrefix_card,← missingPrefix_card]
  exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left A (Finset.range_subset_range.mpr hij))

/-- Once b failures have been seen, the projection agrees on that
prefix and fills every later position in the available interval. -/
theorem cappedProjection_cutoff {A : Finset ℕ} {k b q : ℕ}
    (hq : q ≤ k+b) (hquota : q-prefixCount A q = b) :
    cappedProjection A k b =
      (A ∩ Finset.range q) ∪ (Finset.range (k+b) \ Finset.range q) := by
  classical
  have Hbefore (e : ℕ) (he : e ≤ q) :
      cappedPrefixCount A b e = prefixCount A e := by
    have H := missingPrefix_mono A he
    change e-prefixCount A e ≤ q-prefixCount A q at H
    rw [hquota] at H
    exact max_eq_left (by omega)
  have Hafter (e : ℕ) (he : q ≤ e) :
      cappedPrefixCount A b e = e-b := by
    have H := missingPrefix_mono A he
    change q-prefixCount A q ≤ e-prefixCount A e at H
    rw [hquota] at H
    have Hc : prefixCount A e ≤ e :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
    exact max_eq_right (by omega)
  have hbq : b ≤ q := by omega
  ext e
  by_cases he : e < q
  · have eKm : e < k+b := lt_of_lt_of_le he hq
    have H₀ := Hbefore e he.le
    have H₁ := Hbefore (e+1) (by omega)
    simp only [cappedProjection,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_inter,
      Finset.mem_sdiff,H₀,H₁,prefixCount_succ_exact A e,eKm,he,not_true_eq_false,and_false,or_false,true_and,and_true]
    by_cases h : e ∈ A <;> simp [h]
  · have H₀ := Hafter e (by omega)
    have H₁ := Hafter (e+1) (by omega)
    have hh : e-b < e+1-b := by omega
    simp [cappedProjection,he,H₀,H₁,hh]

/-- The source and projected sets agree through the last failure
of the projected stopping prefix. -/
theorem cappedProjection_agrees_at_last_failure {A : Finset ℕ} {k b q : ℕ}
    (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount (cappedProjection A k b) q = b) (hb : 0 < b)
    (hlast : q-1 ∉ cappedProjection A k b) :
    A ∩ Finset.range q = cappedProjection A k b ∩ Finset.range q := by
  let P := cappedProjection A k b
  have Hlast := prefixCount_succ_exact P (q-1)
  have hl : q-1 ∉ P := hlast
  rw [Nat.sub_add_cancel (by omega),ite_eq_right hl,Nat.add_zero] at Hlast
  have hprev (e : ℕ) (he : e < q) : prefixCount P e = prefixCount A e := by
    have H := missingPrefix_mono P (show e ≤ q-1 by omega)
    change e-prefixCount P e ≤ (q-1)-prefixCount P (q-1) at H
    rw [← Hlast] at H
    change q-prefixCount P q = b at hquota
    have hlt : e-prefixCount P e < b := by omega
    have hp := prefixCount_cappedProjection (A:=A) (k:=k) (b:=b) (e:=e) (by omega)
    change prefixCount P e = max (prefixCount A e) (e-b) at hp
    omega
  have hqEq : prefixCount P q = prefixCount A q := by
    have Hp := prefixCount_cappedProjection (A:=A) (k:=k) (b:=b) (e:=q) hq
    change prefixCount P q = max (prefixCount A q) (q-b) at Hp
    have Hprev := hprev (q-1) (by omega)
    have Hstep := prefixCount_succ_exact A (q-1)
    rw [Nat.sub_add_cancel (by omega),← Hprev,← Hlast] at Hstep
    omega
  ext e
  simp only [Finset.mem_inter,Finset.mem_range]
  by_cases he : e < q
  · have H0 := hprev e he
    have H1 : prefixCount P (e+1) = prefixCount A (e+1) := by
      by_cases hh : e+1=q
      · rw [hh,hqEq]
      · exact hprev _ (by omega)
    rw [prefixCount_succ_exact P e,prefixCount_succ_exact A e,H0] at H1
    change e ∈ A ∧ e < q ↔ e ∈ P ∧ e < q
    by_cases hA : e ∈ A <;> by_cases hP : e ∈ P <;> simp_all
  · simp [he]

theorem quota_fills_tail {C : Finset ℕ} {k b q : ℕ}
    (hC : C.card = k) (hBox : C ⊆ Finset.range (k+b)) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q = b) :
    C = (C ∩ Finset.range q) ∪ (Finset.range (k+b) \ Finset.range q) := by
  let T := C \ Finset.range q
  have H := Finset.card_sdiff_add_card_inter (s:=C) (t:=Finset.range q)
  change T.card+prefixCount C q = C.card at H
  have Hq : prefixCount C q ≤ q := by
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  have he : T.card = k+b-q := by omega
  have ht : T = Finset.range (k+b) \ Finset.range q := by
    apply Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff_left _ hBox)
    rw [Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr hq),Finset.card_range,Finset.card_range,he]
  rw [← ht,Finset.union_comm]
  exact (Finset.sdiff_union_inter C (Finset.range q)).symm

/-- A fibre of the capped projection is exactly one prefix pattern,
provided the chosen prefix ends at its last failure. -/
theorem cappedProjection_eq_iff_pattern {A C : Finset ℕ} {k b q : ℕ}
    (hC : C.card = k) (hBox : C ⊆ Finset.range (k+b))
    (hq0 : 0 < q) (hq : q ≤ k+b) (hquota : q-prefixCount C q = b) (hb : 0 < b)
    (hlast : q-1 ∉ C) :
    cappedProjection A k b = C ↔ A ∩ Finset.range q = C ∩ Finset.range q := by
  constructor
  · intro H
    exact H ▸ cappedProjection_agrees_at_last_failure hq0 hq (H.symm ▸ hquota) hb (H.symm ▸ hlast)
  · intro H
    have Hc := congrArg Finset.card H
    change prefixCount A q = prefixCount C q at Hc
    have hquotaA : q-prefixCount A q = b := by rw [Hc,hquota]
    rw [cappedProjection_cutoff hq hquotaA,H]
    exact (quota_fills_tail hC hBox hq hquota).symm

noncomputable def projectionFiber (P : Finset (Finset ℕ)) (k b : ℕ) (C : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (shiftedRank P k).filter (fun A => cappedProjection A k b = C)

theorem projectionFiber_eq_pattern (P : Finset (Finset ℕ)) {C : Finset ℕ} {k b q : ℕ}
    (hC : C.card=k) (hBox : C ⊆ Finset.range (k+b)) (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q=b) (hb : 0 < b) (hlast : q-1 ∉ C) :
    projectionFiber P k b C = shiftedPattern P q k (C ∩ Finset.range q) := by
  classical
  ext A
  simp only [projectionFiber,shiftedPattern,Finset.mem_filter]
  rw [cappedProjection_eq_iff_pattern hC hBox hq0 hq hquota hb hlast]

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Preimages of a projected set are counted by the prefix ending in
its last failure, with the original generating function weights. -/
theorem projectionFiber_coefficient {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    (hC : C.card=k) (hBox : C ⊆ Finset.range (k+b)) (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q=b) (hb : 0 < b) (hlast : q-1 ∉ C) :
    ((projectionFiber P k b C).card : ℚ) = coeff k (shiftedFaceSeries P *
      momentSubst (X^(prefixCount C q)*(1-X)^b)) := by
  rw [projectionFiber_eq_pattern P hC hBox hq0 hq hquota hb hlast]
  have hS : (C ∩ Finset.range q).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq hC
  have hSq : (C ∩ Finset.range q).card ≤ q :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  change q-(C ∩ Finset.range q).card=b at hquota
  rw [shiftedPattern_coefficient hdown hshift hext Finset.inter_subset_right hS
    (by omega),hquota]
  rfl

#print axioms prefixCount_cappedProjection
#print axioms dominates_cappedProjection
#print axioms cappedProjection_cutoff
#print axioms cappedProjection_agrees_at_last_failure
#print axioms cappedProjection_eq_iff_pattern
#print axioms projectionFiber_coefficient

end HTTrees
