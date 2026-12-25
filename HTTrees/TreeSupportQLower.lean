module

public import HTTrees.TreeSingleVertexNumerical
public import HTTrees.SupportLeafMoment
public import HTTrees.SliceMomentVariance
public import HTTrees.SupportQLowerScalar
public import HTTrees.ForestVertexMeanBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem vertexMomentL_one_le_star (G : SimpleGraph V) (D : Finset V) (v : V)
    {r : ℕ} (hr : 0<r) :
    vertexMomentL G D v r 1 ≤ (maxStar G r : ℚ) := by
  have E := link_coeff_le_maxStar G D v (r-1)
  rw [show r-1+1=r by omega] at E
  unfold vertexMomentL
  rw [map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,show r-1+1=r by omega]
  exact E

theorem vertexMomentL_coeffNN {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 0<r)
    (hm : IsAdmissible G D (2*(r : ℤ))) {f : ℚ⟦X⟧} (hf : CoeffNN f) :
    0≤vertexMomentL G D v r f := by
  rw [vertexMomentL_eq_phi G D v hr,show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
  exact phi_nonneg _ _ (hf.mul (coeffNN_forestH hG (hm.outsideClosed hv)))

theorem vertexMomentL_second_lower {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 2≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    (vertexMomentL G D v r X)^2 ≤ vertexMomentL G D v r 1 *
      (vertexMomentL G D v r (X*X) + 4/(27*((r : ℚ)-1))*vertexMomentL G D v r 1) := by
  let H := forestH G (outsideClosed G D v) (2*(r : ℤ)-1)
  have R := phi_slice_two_moment (k:=r-1) (B:=r) (H:=H) (coeffNN_forestH hG (hm.outsideClosed hv)) hr
  rw [show r-1+r=2*r-1 by omega,pow_two X] at R
  rw [vertexMomentL_eq_phi G D v (by omega) X,vertexMomentL_eq_phi G D v (by omega) 1,
    vertexMomentL_eq_phi G D v (by omega) (X*X),
    show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega,one_mul]
  rw [show (4/27 : ℚ)/((r : ℚ)-1)=4/(27*((r : ℚ)-1)) by rw [div_div]] at R
  exact R

/-- A single leaf and its support suffice for the elementary Q lower
bound, without any of the later core-degree case analysis. -/
theorem forest_Q_lower_of_leaf {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {w u : V} (hw : w∈leavesAt G D u) (hu : u∈D)
    {r : ℕ} (hr : 2≤r) (hm : IsAdmissible G D (2*(r : ℤ))) :
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    1/(1+a+4/(27*((r : ℚ)-1)))≤Q := by
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  let d := vertexMomentL G D u r X/P
  let Y := vertexMomentL G D u r 1/P
  let e := vertexMomentL G D u r (X*X)/P
  let ε : ℚ := 4/(27*((r : ℚ)-1))
  change 1/(1+a+ε)≤Q
  have Ppos : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG (by omega) hm)
  have hn : P≠0 := ne_of_gt Ppos
  have hε : 0≤ε := by
    have H : (2 : ℚ)≤r := by exact_mod_cast hr
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith))
  have hf (f : ℚ⟦X⟧) (hf : CoeffNN f) : 0≤vertexMomentL G D u r f/P :=
    div_nonneg (vertexMomentL_coeffNN hG hu (by omega) hm hf) Ppos.le
  have V := forest_leaf_star_eq hw hu r
  have Yle : Y≤1-d := by
    have J := div_le_div_of_nonneg_right
      (forest_support_moment_le_leaf hG hw hu (by omega) hm coeffNN_one) Ppos.le
    rw [V,sub_div,div_self hn] at J
    exact J
  have Qge : 1-d≤Q := by
    have J := div_le_div_of_nonneg_right (vertexMomentL_one_le_star G D w (by omega : 0<r)) Ppos.le
    rw [V,sub_div,div_self hn] at J
    exact J
  have hda : d+e≤a := by
    have J := div_le_div_of_nonneg_right (forest_support_moment_le_leaf hG hw hu (by omega) hm coeffNN_X) Ppos.le
    dsimp only [a,e]
    rw [forest_leaf_moment_split hw hu r X,add_div]
    change vertexMomentL G D u r X/P+e ≤ vertexMomentL G D w r X/P+e
    exact add_le_add J le_rfl
  have hJ : d^2≤Y*(e+ε*Y) := by
    have R := vertexMomentL_second_lower hG hu hr hm
    have L := div_le_div_of_nonneg_right R (sq_nonneg P)
    have E₀ : (vertexMomentL G D u r X)^2/P^2=d^2 := by rw [div_pow]
    have E₁ : vertexMomentL G D u r 1 *
        (vertexMomentL G D u r (X*X)+ε*vertexMomentL G D u r 1)/P^2=Y*(e+ε*Y) := by
      dsimp only [Y,e]
      field_simp
    change (vertexMomentL G D u r X)^2/P^2 ≤ vertexMomentL G D u r 1 *
      (vertexMomentL G D u r (X*X)+ε*vertexMomentL G D u r 1)/P^2 at L
    rwa [E₀,E₁] at L
  exact support_Q_lower (hf X coeffNN_X) (hf 1 coeffNN_one) (hf (X*X) (coeffNN_X.mul coeffNN_X)) hε Yle Qge hda hJ

theorem tree_Q_lower {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 2≤r)
    (hm : MinRankOn G Finset.univ (2*r)) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    1/(1+a+4/(27*((r : ℚ)-1)))≤Q := by
  classical
  have hn : 2*r≤Fintype.card V := by
    obtain ⟨A,hA⟩ := exists_maximalIn G Finset.univ
    exact (hm A hA).trans (Finset.card_le_univ A)
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let instAdj : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨w,hw⟩ := hG.exists_vert_degree_one_of_nontrivial
  have hwc : (G.neighborFinset w).card=1 := hw
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hwc
  have hw' : w∈leavesAt G Finset.univ u := by
    refine mem_leavesAt.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · have h : u∈G.neighborFinset w := by rw [hu]; simp
      simpa using h
    · intro z _ h
      have hz : z∈G.neighborFinset w := by simpa using h
      rwa [hu,Finset.mem_singleton] at hz
  have hA : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  exact forest_Q_lower_of_leaf hG.isAcyclic hw' (Finset.mem_univ u) hr hA

theorem tree_main_moments_bounds {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 5≤r)
    (hm : MinRankOn G Finset.univ (2*r)) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    (0≤a ∧ a≤38766/100000-35/(100*r)) ∧
    (a<32/100 → 1/(1+(32/100)+1/27)≤Q) := by
  let D : Finset V := Finset.univ
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  change (0≤a ∧ _) ∧ _
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have Ppos : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG.isAcyclic (by omega) hA)
  have a0 : 0≤a := by
    apply div_nonneg _ Ppos.le
    rw [momentL_eq_phi]
    exact phi_nonneg _ _ ((coeffNN_X.mul coeffNN_X).mul (coeffNN_forestH hG.isAcyclic hA))
  have hm' : InRange G r := by
    refine ⟨by omega,?_⟩
    intro A hA
    exact hm A (maximalIn_univ_iff.mpr hA)
  have hn : 4*r≤D.card := by simpa [D] using IsTree_four_mul_le_card hG hm'
  have H := forest_vertexMean_A hG.isAcyclic D hr hA hn
  rw [pow_two,show (35/100 : ℚ)/(r : ℚ)=35/(100*r) by rw [div_div]] at H
  refine ⟨⟨a0,(div_le_iff₀ Ppos).mpr H⟩,?_⟩
  intro ha
  have L := tree_Q_lower hG (by omega) hm
  let e : ℚ := 4/(27*((r : ℚ)-1))
  have he : 0≤e ∧ e≤1/27 := by
    have H : (5 : ℚ)≤r := by exact_mod_cast hr
    have hr : 0<27*((r : ℚ)-1) := by linarith
    refine ⟨div_nonneg (by norm_num) hr.le,(div_le_div_iff₀ hr (by norm_num)).mpr ?_⟩
    linarith
  have E : 1/(1+32/100+1/27 : ℚ) ≤ 1/(1+a+e) := by
    apply (div_le_div_iff₀ (by norm_num) (by linarith [he.1])).mpr
    linarith [he.2]
  exact E.trans L

theorem tree_transition_of_C1 {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 3≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ)<F.card) :
    let P := momentL G Finset.univ (k+2) X
    let a := momentL G Finset.univ (k+2) (X*X)/P
    let Q := (maxStar G (k+2) : ℚ)/P
    (32/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*(k+2 : ℕ))≤Q) →
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) := by
  dsimp only
  intro hC1
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have H := tree_main_moments_bounds hG (by omega : 5≤k+2) hm'
  have U : (38766/100000 : ℚ)-35/(100*(↑(k+2 : ℕ) : ℚ))≤38766/100000 := by
    linarith only [show (0:ℚ)≤35/(100*(↑(k+2 : ℕ) : ℚ)) by positivity]
  exact tree_transition_of_vertex_scalars hG hk hm hF hI hSM (H.1.2.trans U) H.2 hC1

#print axioms forest_Q_lower_of_leaf
#print axioms tree_Q_lower
#print axioms tree_transition_of_C1

end HTTrees.Exterior
