module

public import HTTrees.TreeMatchingClipping
public import HTTrees.TreeMatchingCoreWeights

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

private theorem matching_sum_min_lower (U : Finset V) (d : V → ℚ) (δ : ℚ)
    (hδ : 0≤δ) (hd : ∀ v,0≤d v) (H : δ≤∑ v∈U,d v) :
    δ≤∑ v∈U,min (d v) δ := by
  classical
  by_cases C : ∃ v∈U, δ≤d v
  · obtain ⟨v,hv,h⟩ := C
    have I := Finset.single_le_sum (f:=fun v => min (d v) δ) (fun w _=>le_min (hd w) hδ) hv
    rwa [min_eq_right h] at I
  · rwa [Finset.sum_congr rfl (fun v hv => min_eq_left (le_of_not_ge (fun h => C ⟨v,hv,h⟩)))]

/-- Clipped weight realization in the second M1 range. The cost of the
outer vertices is exactly one half per vertex; the core keeps W. -/
theorem matching_second_core_clipping (hG : G.IsTree) (root : V) {K : ℕ}
    (hm : MinRankOn G Finset.univ K) (C S : Finset V) (d e W : V → ℚ)
    {t δ g : ℚ} (ht : 0<t) (hδ : 0≤δ) (hg : 0≤g)
    (hg' : g≤matchingLambda*matchingH0 t δ/2)
    (d0 : ∀ v,0≤d v) (e0 : ∀ v,0≤e v)
    (hW : ∀ v∈C,e v+(1-templateR)*min (d v) δ≤W v)
    (hPaired : ∀ v∉C, ∃ w∉C,G.Adj v w)
    (hOuter : ∀ v∈C,∀ w, G.Adj v w → (w∉C ↔ w∈S))
    (hD : ∀ v∈C,δ≤∑ w∈fractionalNeighbors G v,d w)
    (hE : ∀ v∈C,t≤d v+∑ w∈fractionalNeighbors G v,e w)
    (hS : ∀ s∈S,d s+e s≤t ∧ e s≤templateR*d s)
    (hM7 : ∀ v∈C,e v≤t-matchingB t δ/2)
    (hW0 : ∀ v∈C,(fractionalNeighbors G v∩S).card=0 → d v≤W v)
    (hW1 : ∀ v∈C,(fractionalNeighbors G v∩S).card=1 → d v-g≤W v) :
    (K:ℚ)*matchingB t δ≤
      ((Finset.univ \ C).card:ℚ)*(matchingB t δ/2)+∑ v∈C,W v := by
  classical
  let B := matchingB t δ
  let A (v : V) : ℚ := if v∈C then W v else B/2
  let U (v : V) := fractionalNeighbors G v
  let N (v : V) := U v∩S
  have Bp : 0<B := by unfold B matchingB; nlinarith only [ht,mul_nonneg (show 0≤1-templateR by norm_num [templateR]) hδ]
  have A0 (v : V) : 0≤A v := by
    by_cases h : v∈C
    · simpa only [A,if_pos h] using (show 0≤W v from
        (add_nonneg (e0 v) (mul_nonneg (by norm_num [templateR]) (le_min (d0 v) hδ))).trans (hW v h))
    · rw [show A v=B/2 from ite_eq_right h]; positivity
  have Core (v w : V) (hv : v∈C) (hw : w∈U v) (K : w∉S) : w∈C := by
    by_contra h
    exact K ((hOuter v hv w (mem_fractionalNeighbors.mp hw)).mp h)
  have supHalf (v w : V) (hv : v∈C) (hw : w∈N v) : A w=B/2 := by
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
    exact ite_eq_right ((hOuter v hv w (mem_fractionalNeighbors.mp a)).mpr b)
  have Wfloor (v : V) (hv : v∈C) : e v≤W v :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num [templateR]) (le_min (d0 v) hδ))).trans (hW v hv)
  have clipSum (v : V) (f : V → ℚ) :
      ∑ w∈clipClosed G v,f w=f v+∑ w∈U v,f w := by
    unfold clipClosed U
    rw [Finset.sum_insert (fun h => (mem_fractionalNeighbors.mp h).ne rfl)]
  have split (v j : V) (hj : j∈clipClosed G v) :
      ∑ w∈clipClosed G v,A w=(∑ w∈(clipClosed G v).erase j,A w)+A j :=
    (Finset.sum_erase_add _ _ hj).symm
  have extFloor (v w : V) (hv : v∈C) (hw : w∈U v) (hn : w∉N v) : e w≤A w := by
    have WC := Core v w hv hw (fun h => hn (Finset.mem_inter.mpr ⟨hw,h⟩))
    simpa [A,WC] using Wfloor w WC
  have n0 (v : V) (hv : v∈C) (h0 : (N v).card=0) :
      B≤∑ w∈clipClosed G v,A w := by
    have J (w : V) (hw : w∈U v) : w∈C :=
      Core v w hv hw (fun h => by
        have K : w∈N v := Finset.mem_inter.mpr ⟨hw,h⟩
        rw [Finset.card_eq_zero.mp h0] at K
        exact Finset.notMem_empty _ K)
    have E := Finset.sum_le_sum (s:=U v) (fun w hw => hW w (J w hw))
    simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum] at E
    have EA : (∑ w∈U v,W w)=∑ w∈U v,A w :=
      Finset.sum_congr rfl fun w hw => (ite_eq_left (J w hw)).symm
    rw [EA] at E
    have R := matching_sum_min_lower (U v) d δ hδ d0 (hD v hv)
    have MM := mul_le_mul_of_nonneg_left R (show 0≤1-templateR by norm_num [templateR])
    rw [clipSum,show A v=W v from ite_eq_left hv]
    unfold B matchingB
    linarith only [E,MM,hE v hv,hW0 v hv h0]
  have n1 (v s : V) (hv : v∈C) (hN : N v={s}) :
      B/2≤∑ w∈(clipClosed G v).erase s,A w := by
    have sN : s∈N v := by rw [hN]; simp
    have sU := (Finset.mem_inter.mp sN).1
    have sS := (Finset.mem_inter.mp sN).2
    have sv : s≠v := (mem_fractionalNeighbors.mp sU).ne.symm
    have sC : s∈clipClosed G v := mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp sU))
    have F (w : V) (hw : w∈(U v).erase s) : e w≤A w := by
      obtain ⟨hne,h⟩ := Finset.mem_erase.mp hw
      apply extFloor v w hv h
      rw [hN]
      exact fun q => hne (Finset.mem_singleton.mp q)
    have Sum := Finset.sum_le_sum F
    have S₁ := Finset.sum_erase_add (U v) e sU
    have S₂ := Finset.sum_erase_add (U v) A sU
    have S₃ := split v s sC
    rw [clipSum,← S₂,show A v=W v from ite_eq_left hv] at S₃
    have K := hW1 v hv (by change (N v).card=1; rw [hN,Finset.card_singleton])
    have ecap : e s≤templateR*t/(1+templateR) := by
      have P : 0<1+templateR := by norm_num [templateR]
      apply (le_div_iff₀ P).mpr
      have H := mul_le_mul_of_nonneg_left (hS s sS).1 (show 0≤templateR by norm_num [templateR])
      nlinarith only [H,(hS s sS).2]
    have num : B/2≤t-templateR*t/(1+templateR)-g := by
      unfold B matchingB
      norm_num [matchingLambda,matchingH0,templateR] at *
      linarith only [hg']
    linarith only [Sum,S₁,S₃,K,hE v hv,num,ecap]
  have nMany (v : V) (hv : v∈C) (hb : 2≤(N v).card) :
      B≤∑ w∈clipClosed G v,A w := by
    obtain ⟨w,hw,z,hz,hne⟩ := Finset.one_lt_card.mp (by omega : 1<(N v).card)
    have D : ({w,z}:Finset V)⊆clipClosed G v := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp hw).1))
      · exact mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp hz).1))
    have E := Finset.sum_le_sum_of_subset_of_nonneg (f:=A) D (fun _ _ _=> A0 _)
    rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,supHalf v w hv hw,supHalf v z hv hz] at E
    linarith only [E]
  have outerClosed (v : V) (hv : v∉C) : B≤∑ w∈clipClosed G v,A w := by
    obtain ⟨w,hw,ha⟩ := hPaired v hv
    have E := Finset.single_le_sum (f:=A) (s:=U v) (fun _ _=>A0 _) (mem_fractionalNeighbors.mpr ha)
    rw [clipSum,show A v=B/2 from ite_eq_right hv]
    rw [show A w=B/2 from ite_eq_right hw] at E
    linarith only [E]
  have Closed (v : V) : B≤∑ w∈clipClosed G v,A w := by
    by_cases hv : v∈C
    · by_cases H : (N v).card=0
      · exact n0 v hv H
      · by_cases K : (N v).card=1
        · obtain ⟨s,hs⟩ := Finset.card_eq_one.mp K
          have sN : s∈N v := by rw [hs]; simp
          have sm := mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp sN).1))
          rw [split v s sm,supHalf v s hv sN]
          have J := n1 v s hv hs
          linarith only [J]
        · exact nMany v hv (by omega)
    · exact outerClosed v hv
  have Rest (v j : V) (adj : G.Adj v j) (_ : B/2≤A j) :
      B/2≤∑ w∈(clipClosed G v).erase j,A w := by
    have jU := mem_fractionalNeighbors.mpr adj
    have jC := mem_clipClosed.mpr (Or.inr adj)
    by_cases hv : v∈C
    · by_cases ex : ∃ s∈N v,s≠j
      · obtain ⟨s,hs,ne⟩ := ex
        have S : s∈(clipClosed G v).erase j :=
          Finset.mem_erase.mpr ⟨ne,mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp hs).1))⟩
        have E := Finset.single_le_sum (f:=A) (fun _ _=> A0 _) S
        rwa [supHalf v s hv hs] at E
      · have D : N v⊆{j} := fun w hw => Finset.mem_singleton.mpr (by by_contra h; exact ex ⟨w,hw,h⟩)
        by_cases jN : j∈N v
        · exact n1 v j hv (Finset.Subset.antisymm D (Finset.singleton_subset_iff.mpr jN))
        · have empty : N v=∅ := Finset.eq_empty_iff_forall_notMem.mpr
            fun w hw => jN ((Finset.mem_singleton.mp (D hw)) ▸ hw)
          have vA := hW0 v hv (by change (N v).card=0; rw [empty,Finset.card_empty])
          have jcv : j∈C := Core v j hv jU (fun K=>jN (Finset.mem_inter.mpr ⟨jU,K⟩))
          have F (w : V) (hw : w∈(U v).erase j) : e w≤A w :=
            extFloor v w hv (Finset.mem_erase.mp hw).2 (by rw [empty]; simp)
          have E := Finset.sum_le_sum F
          have W₁ := Finset.sum_erase_add (U v) e jU
          have W₂ := Finset.sum_erase_add (U v) A jU
          have W₃ := split v j jC
          rw [clipSum,← W₂,show A v=W v from ite_eq_left hv] at W₃
          linarith only [E,W₁,W₃,vA,hE v hv,hM7 j jcv]
    · have V : v∈(clipClosed G v).erase j :=
        Finset.mem_erase.mpr ⟨adj.ne,mem_clipClosed.mpr (Or.inl rfl)⟩
      have E := Finset.single_le_sum (f:=A) (fun _ _=> A0 _) V
      rwa [show A v=B/2 from ite_eq_right hv] at E
  have L := matching_clipping_no_foreign_cap hG root hm A Bp A0 Closed Rest
  rw [← Finset.sum_sdiff (Finset.subset_univ C)] at L
  have CC : (∑ v∈C,A v)=∑ v∈C,W v := Finset.sum_congr rfl fun v hv => ite_eq_left hv
  have NN : (∑ v∈Finset.univ \ C,A v)=((Finset.univ \ C).card:ℚ)*(B/2) := by
    rw [Finset.sum_congr rfl (fun v hv => show A v=B/2 from ite_eq_right (Finset.mem_sdiff.mp hv).2),
      Finset.sum_const,nsmul_eq_mul]
  simpa only [CC,NN] using L

#print axioms matching_second_core_clipping

end HTTrees.Exterior
