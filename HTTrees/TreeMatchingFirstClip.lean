module

public import HTTrees.TreeMatchingClipping
public import HTTrees.TreeMatchingFirstOrder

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
theorem matching_first_core_clipping_of_order (hG : G.IsTree) (root : V) {K : ℕ}
    (hm : MinRankOn G Finset.univ K) (C S : Finset V) (d e W : V → ℚ)
    {t δ g : ℚ} (ht : 0<t) (hδ : 0≤δ) (hg : 0≤g)
    (hg' : g≤matchingLambda*matchingH0 t δ/2)
    (d0 : ∀ v,0≤d v) (e0 : ∀ v,0≤e v)
    (hWnonneg : ∀ v∈C,0≤W v)
    (hW : ∀ v∈C,(∃ w∈C,G.Adj v w) → e v+(1-templateR)*min (d v) δ≤W v)
    (hPaired : ∀ v∉C, ∃ w∉C,G.Adj v w)
    (hOuter : ∀ v∈C,∀ w, G.Adj v w → (w∉C ↔ w∈S))
    (hD : ∀ v∈C,δ≤∑ w∈fractionalNeighbors G v,d w)
    (hE : ∀ v∈C,t≤d v+∑ w∈fractionalNeighbors G v,e w)
    (hS : ∀ s∈S,d s+e s≤t ∧ e s≤templateR*d s)
    (hW0 : ∀ v∈C,(fractionalNeighbors G v∩S).card=0 → d v≤W v)
    (hW1 : ∀ v∈C,(fractionalNeighbors G v∩S).card=1 → d v-g≤W v)
    (hOrder : let m := matchingB t δ/2
      let A (v : V) := if v∈C then W v else m
      ∀ v j, v∈C → (fractionalNeighbors G v∩S).card=0 →
        (∑ u∈clipClosed G v,min (A u) m)<2*m →
        G.Adj v j → m≤A j → ∀ w,G.Adj j w → w≠v → min (A w) m<min (A v) m) :
    (K:ℚ)*matchingB t δ≤
      ((Finset.univ \ C).card:ℚ)*(matchingB t δ/2)+∑ v∈C,W v := by
  classical
  let B := matchingB t δ
  let A (v : V) : ℚ := if v∈C then W v else B/2
  let U (v : V) := fractionalNeighbors G v
  let N (v : V) := U v∩S
  have Bp : 0<B := by unfold B matchingB; nlinarith only [ht,mul_nonneg (show 0≤1-templateR by norm_num [templateR]) hδ]
  have W0 (v : V) (hv : v∈C) (h : ∃ w∈C,G.Adj v w) : 0≤W v :=
    (add_nonneg (e0 v) (mul_nonneg (by norm_num [templateR]) (le_min (d0 v) hδ))).trans (hW v hv h)
  have A0 (v : V) : 0≤A v := by
    by_cases h : v∈C
    · simpa only [A,if_pos h] using hWnonneg v h
    · rw [show A v=B/2 from ite_eq_right h]; positivity
  have Core (v w : V) (hv : v∈C) (hw : w∈U v) (K : w∉S) : w∈C := by
    by_contra h
    exact K ((hOuter v hv w (mem_fractionalNeighbors.mp hw)).mp h)
  have supHalf (v w : V) (hv : v∈C) (hw : w∈N v) : A w=B/2 := by
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hw
    exact ite_eq_right ((hOuter v hv w (mem_fractionalNeighbors.mp a)).mpr b)
  have Wfloor (v : V) (hv : v∈C) (h : ∃ w∈C,G.Adj v w) : e v≤W v :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num [templateR]) (le_min (d0 v) hδ))).trans (hW v hv h)
  have clipSum (v : V) (f : V → ℚ) :
      ∑ w∈clipClosed G v,f w=f v+∑ w∈U v,f w := by
    unfold clipClosed U
    rw [Finset.sum_insert (fun h => (mem_fractionalNeighbors.mp h).ne rfl)]
  have split (v j : V) (hj : j∈clipClosed G v) :
      ∑ w∈clipClosed G v,A w=(∑ w∈(clipClosed G v).erase j,A w)+A j :=
    (Finset.sum_erase_add _ _ hj).symm
  have extFloor (v w : V) (hv : v∈C) (hw : w∈U v) (hn : w∉N v) : e w≤A w := by
    have WC := Core v w hv hw (fun h => hn (Finset.mem_inter.mpr ⟨hw,h⟩))
    simpa [A,WC] using Wfloor w WC ⟨v,hv,(mem_fractionalNeighbors.mp hw).symm⟩
  have n0 (v : V) (hv : v∈C) (h0 : (N v).card=0) :
      B≤∑ w∈clipClosed G v,A w := by
    have J (w : V) (hw : w∈U v) : w∈C :=
      Core v w hv hw (fun h => by
        have K : w∈N v := Finset.mem_inter.mpr ⟨hw,h⟩
        rw [Finset.card_eq_zero.mp h0] at K
        exact Finset.notMem_empty _ K)
    have E := Finset.sum_le_sum (s:=U v) (fun w hw => hW w (J w hw) ⟨v,hv,(mem_fractionalNeighbors.mp hw).symm⟩)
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
  have Loc (v : V) (hv : v∈C) (hb : 0<(N v).card) :
      B≤∑ w∈clipClosed G v,min (A w) (B/2) := by
    by_cases h : (N v).card=1
    · obtain ⟨s,S⟩ := Finset.card_eq_one.mp h
      have sN : s∈N v := by rw [S]; simp
      have sm := mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp sN).1))
      have Eq := Finset.sum_erase_add (clipClosed G v) (fun u=>min (A u) (B/2)) sm
      rw [supHalf v s hv sN,min_self] at Eq
      by_cases Cap : ∃ w∈(clipClosed G v).erase s,B/2≤A w
      · obtain ⟨w,hw,E⟩ := Cap
        have L := Finset.single_le_sum (f:=fun u=>min (A u) (B/2))
          (fun z _=>le_min (A0 z) (by positivity)) hw
        rw [min_eq_right E] at L
        linarith only [Eq,L]
      · have L := Finset.sum_congr (s₁:=(clipClosed G v).erase s) rfl
          (fun w hw=>min_eq_left (le_of_not_ge (fun e=>Cap ⟨w,hw,e⟩)))
        rw [L] at Eq
        linarith only [Eq,n1 v s hv S]
    · have h2 : 1<(N v).card := by omega
      obtain ⟨w,hw,z,hz,hne⟩ := Finset.one_lt_card.mp h2
      have D : ({w,z}:Finset V)⊆clipClosed G v := by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp hw).1))
        · exact mem_clipClosed.mpr (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_inter.mp hz).1))
      have E := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun u=>min (A u) (B/2)) D
        (fun _ _ _=>le_min (A0 _) (by positivity))
      rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,supHalf v w hv hw,supHalf v z hv hz,min_self] at E
      linarith only [E]
  have outLoc (v : V) (hv : v∉C) :
      B≤∑ w∈clipClosed G v,min (A w) (B/2) := by
    obtain ⟨w,hw,ha⟩ := hPaired v hv
    have E := Finset.single_le_sum (f:=fun u=>min (A u) (B/2)) (s:=U v)
      (fun z _=>le_min (A0 z) (by positivity)) (mem_fractionalNeighbors.mpr ha)
    rw [clipSum,show A v=B/2 from ite_eq_right hv,min_self]
    rw [show A w=B/2 from ite_eq_right hw,min_self] at E
    linarith only [E]
  have Closed (v : V) : B≤∑ w∈clipClosed G v,A w := by
    by_cases hv : v∈C
    · by_cases H : (N v).card=0
      · exact n0 v hv H
      · exact (Loc v hv (by omega)).trans (Finset.sum_le_sum fun u _=>min_le_left _ _)
    · exact (outLoc v hv).trans (Finset.sum_le_sum fun u _=>min_le_left _ _)
  have BE : 2*(B/2)=B := by ring
  have hc : ∀ v j, (∑ u∈clipClosed G v,min (A u) (B/2))<2*(B/2) →
      G.Adj v j → B/2≤A j → ∀ w,G.Adj j w → w≠v → min (A w) (B/2)<min (A v) (B/2) := by
    intro v j hbad adj cap w aw ne
    have hv : v∈C := by
      by_contra hv
      have E := outLoc v hv
      linarith only [E,hbad]
    have hn : (N v).card=0 := by
      by_contra H
      have E := Loc v hv (by omega)
      linarith only [E,hbad]
    exact hOrder v j hv hn hbad adj cap w aw ne
  have L := tree_C1_clipping_bound hG root hm A (m:=B/2) (by positivity) A0
    (by simpa only [BE] using Closed) hc
  rw [BE] at L
  rw [← Finset.sum_sdiff (Finset.subset_univ C)] at L
  have CC : (∑ v∈C,A v)=∑ v∈C,W v := Finset.sum_congr rfl fun v hv => ite_eq_left hv
  have NN : (∑ v∈Finset.univ \ C,A v)=((Finset.univ \ C).card:ℚ)*(B/2) := by
    rw [Finset.sum_congr rfl (fun v hv => show A v=B/2 from ite_eq_right (Finset.mem_sdiff.mp hv).2),
      Finset.sum_const,nsmul_eq_mul]
  simpa only [CC,NN] using L

#print axioms matching_first_core_clipping_of_order

end HTTrees.Exterior
