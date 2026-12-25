module

public import HTTrees.ExteriorAtomicCentralReduce
public import HTTrees.ExteriorAtomicFirstMass
public import HTTrees.Statement

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem link_coeff_le_maxStar {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ) :
    coeff r (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)) ≤
      (maxStar G (r+1) : ℚ) := by
  rw [← ratSeries_independence,ratSeries,coeff_map,coeff_independenceSeries_X]
  have H : (degreeFaces G (outsideClosed G D v) r).card ≤ (star G (r+1) v).card := by
    classical
    have H (s : Finset V) (hs : s∈degreeFaces G (outsideClosed G D v) r) : v∉s :=
      fun h => (mem_outsideClosed.mp ((mem_degreeFaces.mp hs).1 h)).2.1 rfl
    apply Finset.card_le_card_of_injOn (insert v)
    · intro s hs
      obtain ⟨hsub,hI,hcard⟩ := mem_degreeFaces.mp hs
      exact mem_star.mpr ⟨by rw [Finset.card_insert_of_notMem (H s hs),hcard],
        independent_insert_iff.mpr ⟨hI,fun x hx => (mem_outsideClosed.mp (hsub hx)).2.2⟩,
        Finset.mem_insert_self _ _⟩
    · intro a ha b hb he
      simpa only [Finset.erase_insert (H a ha),Finset.erase_insert (H b hb)] using
        congrArg (fun s : Finset V => s.erase v) he
  have E : (star G (r+1) v).card ≤ maxStar G (r+1) :=
    Finset.le_sup (f:=fun v => (star G (r+1) v).card) (Finset.mem_univ v)
  simpa only [Int.coe_castRingHom,Int.cast_natCast] using (show (((degreeFaces G (outsideClosed G D v) r).card : ℕ) : ℚ) ≤ _ by exact_mod_cast H.trans E)

/-- The central-case rank witness (T13), using the actual size of the
shifted rank layer rather than a lower bound assumed for interpolation. -/
theorem exterior_atomic_t13_central {n k : ℕ} (hk : 0<k)
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {D : Finset (Fin n)} {v : Fin n}
    (hv : v∈D) (l : List (Fin n)) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G (outsideClosed G D v) X)
    (hBranch : N.branches=geom (-1)*((branchDeletingDomains G (D.erase v) l).map
      (fun E => independenceSeries G E X)).sum)
    (hm : MinRankOn G D (2*k+4))
    (hmB : ∀ E∈branchDeletingDomains G (D.erase v) l,MinRankOn G E (2*k+3))
    {s beta u M e S : ℚ} (hs : 1/3<s ∧ s<2/3) (hu : 0  ≤  u ∧ u  ≤  beta)
    (hb : 2/3  ≤  beta ∧ beta  ≤  1) (he : 0  ≤  e)
    (hS : coeff (k+1) (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)) ≤ S) (hSM : S<M)
    (hM : M  ≤  N.A k beta+N.D k (1-beta)+N.C k s+
      min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*e)
    (hAB : u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u) :
    ∃ d : ℕ, 1  ≤  d ∧ d  ≤  k ∧ S-2*e/((k : ℚ)/n) <
      momentL G D (k+2) ((1-momentX^d)*momentF)+
        momentL G (outsideClosed G D v) (k+1) (momentX^d) := by
  let J := outsideClosed G D v
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have ⟨hB,hC⟩ := forest_atomic_transition_coeffNN hG l N hLink hBranch (2*k+2) hmJ hmB
  have ⟨hW,hpmin⟩ := forest_first_two_omitted_prefix_mass hk hG hmJ
  have hW' : 0<quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1) := by rw [hLink]; exact hW
  have hpmin' (c : ℚ) (hc₀ : 2/3<c) (hc₁ : c ≤ 1) :
      (k : ℚ)/n*quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1) ≤
        atomicQuotaMass (numeratorNormalize (2*k+2) N.link) k (k+1) c := by rw [hLink]; exact hpmin c hc₀ hc₁
  obtain ⟨m,hm0,hInt⟩ := N.central_reduction k hk hs hu hb hB hC hW' hpmin' hM hAB
  have hn : 2*k+4 ≤ n := hm.le_domain_card.trans (by simpa using Finset.card_le_univ D)
  have hn0 : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hp₀ : 0<(k : ℚ)/n := div_pos (by exact_mod_cast hk) hn0
  have hp₁ : (k : ℚ)/n ≤ 1 := (div_le_iff₀ hn0).mpr (by
    simp only [one_mul]; exact_mod_cast (show k ≤ n by omega))
  have HB : N.U k 0+N.V k 0+N.G k 0 ≤ S := by
    rw [N.UVG_base k,hLink]
    change coeff (k+2) (X^2*(geom (-1)*independenceSeries G J X)+
      X*(geom (-1)*independenceSeries G J X)) ≤ S
    rw [show (X^2*(geom (-1)*independenceSeries G J X)+X*(geom (-1)*independenceSeries G J X) : ℚ⟦X⟧)=
      X*(((1+X)*geom (-1))*independenceSeries G J X) by ring,
      one_add_X_mul_geom_neg,one_mul,coeff_succ_X_mul]
    exact hS
  obtain ⟨d,hd₀,hd₁,hd⟩ := m.integer_witness (fun d => N.U k d+N.V k d+N.G k d)
    hk hSM hInt hp₀ hp₁ he HB hm0
  rw [forest_atomic_transition_t10 G hv l hl hH hJ N hLink hBranch hd₁] at hd
  exact ⟨d,hd₀,hd₁,hd⟩

#print axioms exterior_atomic_t13_central

end HTTrees.Exterior
