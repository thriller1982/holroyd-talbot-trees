module

public import HTTrees.ExteriorSingleVertex
public import HTTrees.SingleVertexLargeNumeric
public import HTTrees.ForestTransitionSmallBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

theorem forestNormalization_ge_choose {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ}
    (hr : 0<r) (hm : IsAdmissible G D (2*(r : ℤ))) :
    (((2*r-1).choose (r-1) : ℕ) : ℚ)≤momentL G D r X := by
  let H := forestH G D (2*(r : ℤ))
  have hH : CoeffNN H := coeffNN_forestH hG hm
  rw [momentL_eq_phi]
  have E := phi_X_mul (r-1) (2*r-1) H
  rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at E
  change _ ≤ phi r (2*r) (X*H)
  rw [E,phi]
  have hz : (0 : ℕ)∈Finset.range (r-1+1) := by simp
  have h0 : coeff 0 H=1 := by
    have H0 := forestH_coeff_zero_nat G D (2*r)
    push_cast at H0
    exact H0
  have B := Finset.single_le_sum (f:=fun i => coeff i H * (((2*r-1-i).choose (r-1-i)) : ℚ))
    (fun i _ => mul_nonneg (hH i) (by positivity)) hz
  simpa only [h0,Nat.sub_zero,one_mul] using B

theorem forest_single_large_small_excluded {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {v : Fin n} {r : ℕ} (hr : 4≤r) (hr' : r≤21) (hm : MinRankOn G Finset.univ (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G Finset.univ r) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    0≤a → a≤transitionSmallA r →
    1/(1+a+4/(27*((r : ℚ)-1)))≤Q →
    (29/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) →
    (familyContractionRank F (supportCovector {v}) : ℚ) ≤ forestThreshold G Finset.univ {v} (r-1) := by
  let D : Finset (Fin n) := Finset.univ
  have hv : v∈D := Finset.mem_univ v
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  change 0≤a → a≤transitionSmallA r → _ → _ → _
  intro ha hb hq0 hq1
  by_contra! hL
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have Ppos : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG (by omega) hA)
  have Hv : vertexMomentL G D v r 1=coeff (r-1)
      (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL,map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have Hv0 : 0≤vertexMomentL G D v r 1 := by
    rw [Hv,← ratSeries_independence,ratSeries,coeff_map,coeff_independenceSeries_X]
    simp only [Int.coe_castRingHom,Int.cast_natCast]
    positivity
  have HvQ : vertexMomentL G D v r 1/P≤Q := by
    rw [Hv]
    have E := link_coeff_le_maxStar G D v (r-1)
    rw [show r-1+1=r by omega] at E
    exact div_le_div_of_nonneg_right E Ppos.le
  obtain ⟨d,hd,hd',h⟩ := forest_single_large_template hG (by omega) hm hF hI hSM hL
  have R := forest_transition_small_gap (G:=G) hG hv hr hr' hd (hd'.trans (by omega)) hA
    (mode:=1) (by omega) (by omega) Ppos Q ha hb hq0 hq1 (div_nonneg Hv0 Ppos.le) (fun _ => HvQ) (by omega)
  simp only [ite_true] at R
  have E0 : 0≤(transitionSmallError r 1 : ℚ) := by positivity
  have EP : 0≤transitionP r*transitionEta r := by
    apply mul_nonneg (transitionP_pos_of_rank_check (transitionSmall_rankCheck hr hr')).le
    unfold transitionEta
    norm_num
    apply div_nonneg <;> first | positivity | linarith [(show (4:ℚ)≤r by exact_mod_cast hr)]
  have H := div_lt_div_of_pos_right h Ppos
  have EN : (Q-forestTemplateNumerator G D v r d/P)*(transitionP r*transitionEta r)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H.le) EP
  linarith only [EN,R,E0]

theorem forest_single_large_excluded_of_scalar {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {v : Fin n} {r : ℕ} (hr : 5≤r) (hm : MinRankOn G Finset.univ (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G Finset.univ r) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    a≤38766/100000 →
    (a<32/100 → 1/(1+(32/100)+1/27)≤Q) →
    (32/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) →
    (familyContractionRank F (supportCovector {v}) : ℚ) ≤ forestThreshold G Finset.univ {v} (r-1) := by
  let D : Finset (Fin n) := Finset.univ
  let J := outsideClosed G D v
  let H := D.erase v
  have hv : v∈D := Finset.mem_univ v
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  change a≤38766/100000 → _ → _ → _
  intro ha hq0 hq1
  by_contra! hL
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have Ppos : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG (by omega) hA)
  have Hv : vertexMomentL G D v r 1=coeff (r-1)
      (independenceSeries G J (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL,map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have HvQ : vertexMomentL G D v r 1≤(maxStar G r : ℚ) := by
    rw [Hv]
    have E := link_coeff_le_maxStar G D v (r-1)
    rwa [show r-1+1=r by omega] at E
  obtain ⟨d,hd,hd',h⟩ := forest_single_large_alt hG (by omega) hm hF hI hSM hL
  have R := singleAltBound_large_rank_affine (forestH G J (2*(r : ℤ)-1))
    (forestH G H (2*(r : ℤ)-1)) r d hr hd hd' (coeffNN_forestH hG (hA.outsideClosed hv))
    (vertexDifference_coeffNN hG hv hA)
  have L (f : ℚ⟦X⟧) : vertexMomentL G D v r f=
      phi (r-1) (2*r-1) (f*forestH G J (2*(r : ℤ)-1)) := by
    rw [vertexMomentL_eq_phi G D v (by omega),show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
  have Z := momentL_vertex_decompose (G:=G) hv (by omega : 0<r) (X : ℚ⟦X⟧)
  rw [L X] at Z
  change _ = phi (r-1) (2*r-2) (X*(forestH G H (2*(r : ℤ)-1)-forestH G J (2*(r : ℤ)-1))) + _ at Z
  have L1 := L 1
  rw [one_mul] at L1
  rw [← Z,← L1] at R
  have rpos : (0 : ℚ)<r := by positivity
  have r5 : (5 : ℚ)≤r := by exact_mod_cast hr
  have ucap : 1/(r : ℚ)≤1/5 := (div_le_div_iff₀ rpos (by norm_num)).mpr (by simpa using r5)
  have U := single_vertex_S3 (a:=a) (Q:=Q) (u:=1/r) ha (by positivity) ucap hq0
    (by
      intro A
      have E := hq1 A
      rw [show (53/100 : ℚ)*(1/(r : ℚ))=53/(100*r) by ring]
      exact E)
  have U' := (div_le_iff₀ Ppos).mp (show (145/100)*momentL G D r (X*X)/P≤
      (6996875/10000000-(34/100)*(1/(r : ℚ)))*Q from by
    rw [mul_div_assoc]
    exact U)
  rw [show Q=(maxStar G r : ℚ)/P from rfl,← mul_div_assoc,div_mul_cancel₀ _ (ne_of_gt Ppos)] at U'
  have E := mul_le_mul_of_nonneg_left HvQ (show 0≤(3003125/10000000+(34/100)/(r : ℚ)) by positivity)
  have Ueq : (34/100 : ℚ)*(1/r)=(34/100)/(r : ℚ) := by ring
  rw [Ueq] at U'
  linarith only [h,hSM,R,E,U']

theorem tree_transition_of_vertex_scalars {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 3≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ)<F.card) :
    let P := momentL G Finset.univ (k+2) X
    let a := momentL G Finset.univ (k+2) (X*X)/P
    let Q := (maxStar G (k+2) : ℚ)/P
    a≤38766/100000 →
    (a<32/100 → 1/(1+(32/100)+1/27)≤Q) →
    (32/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*(k+2 : ℕ))≤Q) →
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) := by
  dsimp only
  intro ha hq0 hq1
  rcases tree_transition_unless_single_large hG (by omega) hm hF hI hSM with T|⟨U,v,hU,hUf,hUi,hL⟩
  · exact T
  have E : U⊆degreeFaces G Finset.univ (k+2) := by
    intro A hA
    exact mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hUf A hA).2,(hUf A hA).1⟩
  have hmr : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have C := forest_single_large_excluded_of_scalar hG.isAcyclic (v:=v) (by omega) hmr E hUi
    (by rwa [hU]) ha hq0 (by push_cast at hq1 ⊢; exact hq1)
  rw [show k+2-1=k+1 by omega] at C
  exact ((not_lt_of_ge C) hL).elim

#print axioms tree_transition_of_vertex_scalars
#print axioms forest_single_large_excluded_of_scalar
#print axioms forestNormalization_ge_choose
#print axioms forest_single_large_small_excluded

end HTTrees.Exterior
