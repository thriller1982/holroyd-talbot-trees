module

public import HTTrees.ExteriorAtomicT13
public import HTTrees.ExteriorAtomicFirstMassSmall
public import HTTrees.TreeSmallGapClosing

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem finite_interp_gap_closed {k : ℕ} (hk : 0<k) (m : CutInterpIndex k)
    (F : ℕ→ℚ) {S e p : ℚ} (hp : 0<p) (he : 0≤e)
    (hfrac : m.d=0 → p≤m.frac) (h0 : F 0≤S)
    (h1 : e<p*(S-F 1))
    (hF : ∀ i, 0 < i → i ≤ k → e < S-F i) :
    m.eval F+e<S := by
  by_cases d0 : m.d=0
  · have f0 : p≤m.frac := hfrac d0
    have H : 0<S-F 1 := pos_of_mul_pos_right (he.trans_lt h1) hp.le
    have E := mul_le_mul_of_nonneg_right f0 H.le
    have G := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr m.frac_le_one)
    rw [CutInterpIndex.eval,d0]
    nlinarith only [E,G,h1]
  · rcases lt_or_eq_of_le m.depth_le with h | h
    · have X := hF m.d (by omega) m.depth_le
      have Y := hF (m.d+1) (by omega) (by omega)
      have A := mul_le_mul_of_nonneg_left (le_of_lt (show F m.d+e < S by linarith)) (sub_nonneg.mpr m.frac_le_one)
      have B := mul_le_mul_of_nonneg_left (le_of_lt (show F (m.d+1)+e < S by linarith)) m.frac_nonneg
      rw [CutInterpIndex.eval]
      by_cases Z : m.frac=0
      · rw [Z]; linarith only [X]
      · have B' := mul_lt_mul_of_pos_left (show F (m.d+1)+e<S by linarith) (lt_of_le_of_ne m.frac_nonneg (fun h => Z h.symm))
        nlinarith only [A,B']
    · rw [CutInterpIndex.eval,m.terminal_frac h,h]
      have E := hF k hk le_rfl
      linarith

theorem finite_interp_gap_closed_all {k : ℕ} (m : CutInterpIndex k)
    (F : ℕ→ℚ) {S e : ℚ} (hF : ∀ i, i≤k → e<S-F i) :
    m.eval F+e<S := by
  rcases lt_or_eq_of_le m.depth_le with h | h
  · have X := hF m.d m.depth_le
    have Y := hF (m.d+1) (by omega)
    rw [CutInterpIndex.eval]
    by_cases Z : m.frac=0
    · rw [Z]; linarith only [X]
    · have A := mul_le_mul_of_nonneg_left (le_of_lt (show F m.d+e < S by linarith)) (sub_nonneg.mpr m.frac_le_one)
      have B := mul_lt_mul_of_pos_left (show F (m.d+1)+e < S by linarith)
        (lt_of_le_of_ne m.frac_nonneg (fun h => Z h.symm))
      nlinarith only [A,B]
  · rw [CutInterpIndex.eval,m.terminal_frac h,h]
    have X := hF k le_rfl
    linarith only [X]

theorem exterior_atomic_small_interp_index {n k : ℕ} (hk : 0<k)
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {D : Finset (Fin n)} {v : Fin n}
    (hv : v∈D) (l : List (Fin n)) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G (outsideClosed G D v) X)
    (hBranch : N.branches=geom (-1)*((branchDeletingDomains G (D.erase v) l).map
      (fun E => independenceSeries G E X)).sum)
    (hm : MinRankOn G D (2*k+4))
    (hmB : ∀ E∈branchDeletingDomains G (D.erase v) l,MinRankOn G E (2*k+3))
    {s beta u M e : ℚ} (hs : 1/3<s ∧ s<2/3) (hu : 0≤u ∧ u≤beta) (hb : 2/3≤beta ∧ beta≤1)
    (hM : M≤N.A k beta+N.D k (1-beta)+N.C k s+
      min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+e)
    (hAB : u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u) :
    ∃ m : CutInterpIndex k, (m.d=0 → (k : ℚ)/((outsideClosed G D v).card-2 : ℕ)≤m.frac) ∧
      M≤m.eval (fun d => momentL G D (k+2) ((1-momentX^d)*momentF)+
        momentL G (outsideClosed G D v) (k+1) (momentX^d))+e := by
  let J := outsideClosed G D v
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have ⟨hB,hC⟩ := forest_atomic_transition_coeffNN hG l N hLink hBranch (2*k+2) hmJ hmB
  have ⟨hW,hpmin⟩ := forest_link_first_mass_by_domain_card hk hG hmJ
  have hW' : 0<quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1) := by rw [hLink]; exact hW
  have hpmin' (c : ℚ) (hc₀ : 2/3<c) (hc₁ : c≤1) :
      (k : ℚ)/(J.card-2 : ℕ)*quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1)≤
        atomicQuotaMass (numeratorNormalize (2*k+2) N.link) k (k+1) c := by rw [hLink]; exact hpmin c hc₀ hc₁
  have H : M≤N.A k beta+N.D k (1-beta)+N.C k s+
      min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*(e/2) := by linarith only [hM]
  obtain ⟨m,hm0,hInt⟩ := N.central_reduction k hk hs hu hb hB hC hW' hpmin' H hAB
  refine ⟨m,hm0,?_⟩
  let f (d : ℕ) := N.U k d+N.V k d+N.G k d
  let g (d : ℕ) := momentL G D (k+2) ((1-momentX^d)*momentF)+momentL G J (k+1) (momentX^d)
  have E (d : ℕ) (hd : d≤k) : f d=g d := forest_atomic_transition_t10 G hv l hl hH hJ N hLink hBranch hd
  have e' : m.eval f=m.eval g := by
    unfold CutInterpIndex.eval
    rw [E _ m.depth_le]
    rcases lt_or_eq_of_le m.depth_le with h|h
    · rw [E _ (by omega)]
    · rw [m.terminal_frac h,zero_mul,zero_mul]
  change M≤m.eval f+2*(e/2) at hInt
  rw [e'] at hInt
  linarith only [hInt]

#print axioms exterior_atomic_small_interp_index

end HTTrees.Exterior
