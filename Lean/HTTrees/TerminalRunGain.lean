module

public import HTTrees.RestrictedTerminalDominance
public import HTTrees.RestrictedIntervalGain

@[expose] public section

namespace HTTrees

open Finset

variable {n : ℕ}

def runCandidates (A : Finset (Fin n)) : Finset ℕ :=
  (range (n+1)).filter (fun j => (lowerBlock n j)ᶜ⊆A)

theorem runCandidates_nonempty (A : Finset (Fin n)) : (runCandidates A).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  have E : lowerBlock n 0=univ := by ext x; simp [lowerBlock,x.isLt]
  simp [E]

def terminalRun (A : Finset (Fin n)) : ℕ := (runCandidates A).max' (runCandidates_nonempty A)

theorem finalBlock_subset_mono {i j : ℕ} (h : i≤j) :
    (lowerBlock n i)ᶜ⊆(lowerBlock n j)ᶜ := by
  intro x hx
  apply mem_compl.mpr
  intro H
  exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp H).2.trans_le (by omega)⟩)

theorem terminalRun_le (A : Finset (Fin n)) : terminalRun A≤n := by
  have E := (mem_filter.mp (max'_mem (runCandidates A) (runCandidates_nonempty A))).1
  exact Nat.le_of_lt_succ (mem_range.mp E)

theorem terminalRun_le_card (A : Finset (Fin n)) : terminalRun A≤A.card := by
  have E := (mem_filter.mp (max'_mem (runCandidates A) (runCandidates_nonempty A))).2
  have H := card_le_card E
  change ((lowerBlock n (terminalRun A))ᶜ).card≤A.card at H
  rwa [upperBlock_card (terminalRun_le A)] at H

theorem le_terminalRun_iff (A : Finset (Fin n)) {t : ℕ} (ht : t≤n) :
    t≤terminalRun A ↔ (lowerBlock n t)ᶜ⊆A := by
  constructor
  · intro h
    exact (finalBlock_subset_mono h).trans (mem_filter.mp (max'_mem (runCandidates A) (runCandidates_nonempty A))).2
  · intro h
    apply le_max' 
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩

theorem terminalInterval_eq_runFilter (U : Finset (Finset (Fin n))) {t s : ℕ} (ht : t≤n) (hs : s≤n) :
    terminalInterval (lowerBlock n t) (lowerBlock n s) U =
      U.filter (fun A => t≤terminalRun A ∧ terminalRun A<s) := by
  ext A
  simp only [terminalInterval,mem_filter,← le_terminalRun_iff A ht,← le_terminalRun_iff A hs,not_le]

theorem lexInitial_raises_run_interval_count {U Q : Finset (Finset (Fin n))} {k t s : ℕ}
    (hts : t<s) (ht : t≤k) (hk : k≤n) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace)) (hQ : LexInitial Q k)
    (hc : U.card≤(Q.filter (fun A => terminalRun A<s)).card) :
    (U.filter (fun A => t≤terminalRun A ∧ terminalRun A<s)).card≤
      (Q.filter (fun A => t≤terminalRun A ∧ terminalRun A<s)).card := by
  have tn : t≤n := ht.trans hk
  by_cases hn : s≤n
  · rw [← terminalInterval_eq_runFilter U tn hn,← terminalInterval_eq_runFilter Q tn hn]
    exact lexInitial_raises_final_run_interval_count hts ht hn hk hU hShift hQ
      (by simpa only [← le_terminalRun_iff _ hn,not_le] using hc)
  · have F (A : Finset (Fin n)) : terminalRun A<s := (terminalRun_le A).trans_lt (by omega)
    simp only [F,and_true,le_terminalRun_iff _ tn]
    exact lexInitial_raises_final_block_count ht hk hU hShift hQ (hc.trans (card_le_card (filter_subset _ _)))

def runCount (F : Finset (Finset (Fin n))) (i : ℕ) : ℚ :=
  (F.filter (fun A => terminalRun A=i)).card

theorem runCount_sum_interval (F : Finset (Finset (Fin n))) (t s : ℕ) :
    ∑ i∈(range s).filter (fun i => t ≤ i),runCount F i=
      ((F.filter (fun A => t≤terminalRun A ∧ terminalRun A<s)).card : ℚ) := by
  let G := F.filter (fun A => t≤terminalRun A ∧ terminalRun A<s)
  let J := (range s).filter (fun i => t ≤ i)
  have h (x) (hx : x∈G) : terminalRun x∈J := by
    obtain ⟨_,L,H⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr H,L⟩
  have E := Finset.sum_fiberwise_of_maps_to h (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_one] at E
  change _ = (G.card : ℚ)
  rw [← E]
  apply Finset.sum_congr rfl
  intro i hi
  have I := mem_filter.mp hi
  have H : G.filter (fun A => terminalRun A=i)=F.filter (fun A => terminalRun A=i) := by
    ext x
    simp only [G,mem_filter]
    constructor
    · exact fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,I.2,mem_range.mp I.1⟩,rfl⟩
  rw [H]
  rfl

theorem runCount_weighted_sum {F : Finset (Finset (Fin n))} {k : ℕ}
    (hk : (F : Set (Finset (Fin n))).Sized k) (w : ℕ→ℚ) :
    ∑ i∈range (k+1),w i*runCount F i=∑ A∈F,w (terminalRun A) := by
  have H (A) (hA : A∈F) : terminalRun A∈range (k+1) := by
    exact mem_range.mpr ((terminalRun_le_card A).trans_lt (by rw [hk hA]; omega))
  rw [← Finset.sum_fiberwise_of_maps_to H]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (∑ A∈F.filter (fun A => terminalRun A=i),w (terminalRun A))=
      ∑ _A∈F.filter (fun A => terminalRun A=i),w i from
        Finset.sum_congr rfl fun A hA => congrArg w (mem_filter.mp hA).2]
  simp [runCount,nsmul_eq_mul,mul_comm]

/-- The manuscript's weighted interval estimate for an integral initial
segment, retaining the exact count below the threshold. -/
theorem lexInitial_terminalRun_gain {U Q : Finset (Finset (Fin n))} {k I : ℕ}
    (hk : k≤n) (hI : I≤k+1) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace)) (hQ : LexInitial Q k)
    (w : ℕ→ℚ) (w0 : 0<I → 1≤w 0) (hMon : ∀ t,t+1<I → w t≤w (t+1))
    (hNon : ∀ i≤k,0≤w i)
    (hc : U.card≤(Q.filter (fun A => terminalRun A<I)).card) :
    ((Q.filter (fun A => terminalRun A<I)).card : ℚ)-U.card≤
      (∑ A∈Q,w (terminalRun A))-(∑ A∈U,w (terminalRun A)) := by
  let d (i : ℕ) := runCount Q i-runCount U i
  have suf (t : ℕ) (ht : t<I) :
      0≤∑ j∈(range I).filter (fun j => t≤j),d j := by
    simp only [d,sum_sub_distrib,runCount_sum_interval]
    exact sub_nonneg.mpr (by exact_mod_cast lexInitial_raises_run_interval_count ht (by omega) hk hU hShift hQ hc)
  have aa (j : ℕ) (hij : I≤j) (hj : j<k+1) : 0≤d j := by
    have hc' := hc.trans (card_le_card (show Q.filter (fun A => terminalRun A<I)⊆
        Q.filter (fun A => terminalRun A<j+1) by
      intro A hA
      exact mem_filter.mpr ⟨(mem_filter.mp hA).1,by have E := (mem_filter.mp hA).2; omega⟩))
    have L := lexInitial_raises_run_interval_count (Nat.lt_succ_self j) (by omega) hk hU hShift hQ hc'
    have G (F : Finset (Finset (Fin n))) :
        F.filter (fun A => j≤terminalRun A ∧ terminalRun A<j+1)=F.filter (fun A => terminalRun A=j) := by
      ext A
      simp only [mem_filter]
      exact ⟨fun ⟨h,a,b⟩ => ⟨h,by omega⟩,fun ⟨h,e⟩ => ⟨h,by omega,by omega⟩⟩
    rw [G,G] at L
    unfold d runCount
    exact sub_nonneg.mpr (by exact_mod_cast L)
  have E := weighted_interval_gain hI w d w0 hMon suf (fun j _ hj => hNon j (by omega)) aa
  have H (F : Finset (Finset (Fin n))) :
      (∑ i∈range I,runCount F i)=((F.filter (fun A => terminalRun A<I)).card : ℚ) := by
    simpa only [Nat.zero_le,filter_true, true_and] using runCount_sum_interval F 0 I
  simp only [d,mul_sub,sum_sub_distrib,H,runCount_weighted_sum hQ.1 w,runCount_weighted_sum hU w] at E
  have L : ((U.filter (fun A => terminalRun A<I)).card : ℚ)≤U.card := by exact_mod_cast card_filter_le U _
  linarith only [E,L]

#print axioms lexInitial_terminalRun_gain

end HTTrees
