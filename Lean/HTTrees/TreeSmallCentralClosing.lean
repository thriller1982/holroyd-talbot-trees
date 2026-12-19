module

public import HTTrees.ExteriorSmallInterpolation

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

theorem tree_outsideClosed_card_le_sub_two {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hn : 2≤n) (v : Fin n) : (outsideClosed G Finset.univ v).card≤n-2 := by
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  obtain ⟨w,hw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
  have H : outsideClosed G Finset.univ v ⊆ (Finset.univ.erase v).erase w := by
    intro x hx
    obtain ⟨hu,hv,ha⟩ := mem_outsideClosed.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => ha (h.symm ▸ hw),Finset.mem_erase.mpr ⟨hv,hu⟩⟩
  apply (Finset.card_le_card H).trans_eq
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw.ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem vertexMomentL_eq_link_moment {G : SimpleGraph (Fin n)} (D : Finset (Fin n))
    (v : Fin n) (r : ℕ) (Q : ℚ⟦X⟧) :
    vertexMomentL G D v (r+1) Q = momentL G (outsideClosed G D v) r Q := by
  unfold vertexMomentL momentL
  rw [mul_assoc,coeff_succ_X_mul]
  rfl

theorem forest_full_template_eq_F {G : SimpleGraph (Fin n)} (D : Finset (Fin n))
    (v : Fin n) {r : ℕ} (hr : 0<r) :
    forestTemplateNumerator G D v r r=momentL G D r momentF := by
  have H : momentF=X*((2-X)*X*(1-momentX)⁻¹) := by unfold momentF momentG; ring
  have Z := momentL_shifted_X_vanish (G:=G) D (show r≤r by omega) ((2-X)*X*(1-momentX)⁻¹)
  rw [← H] at Z
  unfold forestTemplateNumerator
  rw [sub_mul,one_mul,map_sub,Z,sub_zero,vertexMomentL_eq_phi _ _ _ hr]
  rw [phi_momentX_pow_vanish (by omega),add_zero]

theorem tree_small_outer_template_excluded {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn : 4*(k+2)≤n)
    (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true)
    (v : Fin n) {M : ℚ} (hSM : (maxStar G (k+2) : ℚ)<M)
    (hOuter : M≤momentL G Finset.univ (k+2) momentF+2*smallNearError k) : False := by
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have A := tree_small_template_scaled_gap (r:=k+2) (d:=k+2) (mode:=0) hG (by omega) (by omega)
    hn hm' hReplay v (by omega) le_rfl (by decide) (fun _ => rfl) (by omega)
  have E : (transitionSmallError (k+2) 0 : ℚ)=2*smallNearError k := by
    simp [transitionSmallError,smallNearError,transitionFastChoose_eq,
      show 2*(k+2)-2=2*k+2 by omega,show k+2-2=k by omega,Nat.cast_mul]
  have F := forest_full_template_eq_F (G:=G) Finset.univ v (r:=k+2) (by omega)
  rw [E,F] at A
  norm_num at A
  linarith only [hSM,hOuter,A]

/-- The arithmetic end of the small-rank central transition. -/
theorem tree_small_central_interpolated_excluded {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k I : ℕ} (hk : 2≤k) (hk' : k≤19) (hn : 4*(k+2)≤n) (hI : I=0 ∨ I=2)
    (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : 5≤k+2 → c1ScalarRowReplay (min (k+2) 160)=true)
    (v : Fin n)
    (hy : I=0 → vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X≤45/100)
    (m : CutInterpIndex k)
    (hfrac : m.d=0 → (k : ℚ)/((outsideClosed G Finset.univ v).card-2 : ℕ)≤m.frac)
    {M : ℚ} (hSM : (maxStar G (k+2) : ℚ)<M)
    (hInterp : M≤m.eval (fun d => momentL G Finset.univ (k+2) ((1-momentX^d)*momentF)+
        momentL G (outsideClosed G Finset.univ v) (k+1) (momentX^d))+smallRefinedBudget k I) : False := by
  let S : ℚ := maxStar G (k+2)
  let F (d : ℕ) := forestTemplateNumerator G Finset.univ v (k+2) d
  let J := outsideClosed G Finset.univ v
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed (Finset.mem_univ v) using 1 <;> omega
  have cardJ : J.card≤n-2 := tree_outsideClosed_card_le_sub_two hG (by omega) v
  have Jpos : (0:ℚ)<((J.card-2 : ℕ) : ℚ) := by
    have H := hmJ.le_domain_card
    exact_mod_cast (show 0<J.card-2 by omega)
  have eqd : (((n-4 : ℕ) : ℚ))=(n : ℚ)-4 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  have den : (0:ℚ)<(n:ℚ)-4 := by
    have N : (8:ℚ)≤n := by exact_mod_cast (show 8≤n by omega)
    linarith
  have e0 : F 0=vertexMomentL G Finset.univ v (k+2) 1 := by
    simp [F,forestTemplateNumerator,momentL]
  have eqF (d : ℕ) :
      momentL G Finset.univ (k+2) ((1-momentX^d)*momentF)+
        momentL G (outsideClosed G Finset.univ v) (k+1) (momentX^d)=F d := by
    exact congrArg (_+·) (vertexMomentL_eq_link_moment _ v (k+1) _).symm
  have hM : M≤m.eval F+smallRefinedBudget k I := by simpa only [eqF] using hInterp
  have G₀ : F 0≤S := by
    rw [e0,vertexMomentL_eq_link_moment]
    simpa [momentL] using link_coeff_le_maxStar G Finset.univ v (k+1)
  have Hrk (d : ℕ) (hd : 1≤d) (hd' : d≤k) :
      smallRefinedBudget k I<(S-F d)*(if I=2 then (k : ℚ)/((n : ℚ)-4) else 1) := by
    have H := tree_small_template_scaled_gap (r:=k+2) (d:=d) (mode:=if I=2 then 1 else 2) hG
      (by omega) (by omega) hn hm' hReplay v hd (by omega) (by split <;> decide)
      (by split <;> omega) (fun h => by
        apply hy
        rcases hI with rfl | rfl
        · rfl
        · simp at h)
    rw [smallRefinedBudget_eq_error hk hI]
    rcases hI with rfl | rfl
    · simpa only [if_neg (by decide : (0:ℕ)≠2),if_neg (by decide : (2:ℕ)≠1)] using H
    · simpa only [ite_true,show k+2-2=k by omega] using H
  have E : m.eval F+smallRefinedBudget k I<S := by
    rcases hI with rfl | rfl
    · apply finite_interp_gap_closed_all
      intro i hi
      by_cases h : i=0
      · subst i
        rw [e0,smallRefinedBudget_eq_error hk (Or.inl rfl)]
        exact tree_small_zero_template_gap hG (by omega) (by omega) hn hm' v (hy rfl)
      · simpa only [if_neg (by decide : (0:ℕ)≠2),mul_one] using Hrk i (by omega) hi
    · have hp : (0:ℚ)<(k:ℚ)/((n:ℚ)-4) := div_pos (by exact_mod_cast (show 0<k by omega)) den
      have hf (h : m.d=0) : (k : ℚ)/((n:ℚ)-4)≤m.frac := by
        apply le_trans _ (hfrac h)
        have E : ((J.card-2 : ℕ) : ℚ)≤(n : ℚ)-4 := by
          rw [← eqd]; exact_mod_cast (show J.card-2≤n-4 by omega)
        exact div_le_div_of_nonneg_left (by positivity) Jpos E
      have posd (i : ℕ) (hi : 0 < i) (hj : i≤k) : smallRefinedBudget k 2 < S-F i := by
        have A : smallRefinedBudget k 2<(S-F i)*((k:ℚ)/((n:ℚ)-4)) := by simpa only [ite_true] using Hrk i hi hj
        have B : 0<S-F i := pos_of_mul_pos_left ((smallRefinedBudget_nonneg k 2).trans_lt A) hp.le
        have C : (k : ℚ)/((n:ℚ)-4)≤1 := (div_le_iff₀ den).mpr (by
          rw [one_mul,← eqd]
          exact_mod_cast (show k≤n-4 by omega))
        exact A.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left C B.le)
      apply finite_interp_gap_closed (by omega) m F hp (smallRefinedBudget_nonneg _ _) hf G₀ _ posd
      simpa only [ite_true,mul_comm] using Hrk 1 (by omega) (by omega)
  exact (not_lt_of_ge (hM.trans E.le)) hSM

#print axioms tree_small_central_interpolated_excluded
#print axioms tree_small_outer_template_excluded

end HTTrees.Exterior
