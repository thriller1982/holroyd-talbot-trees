module

public import HTTrees.TreeDegreeCutMoments
public import HTTrees.TreeDegreeHighCut

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

/-- S4–S5: once the graph supplies the three link rows, every raw vertex
degree of a violating intersecting family is at most .41 P. -/
theorem degree_cap_of_link_rows {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G Finset.univ r) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    (av0 : 362/1000≤c1T G r) (av1 : c1T G r≤templateR)
    (Q0 : templateQ0 (c1T G r)+(53/100)/(r:ℚ)≤c1Q G r)
    (v : Fin n)
    (hrows :
      let Y := c1Sigma G r v
      let y := c1LinkMean G Finset.univ r 1 v
      (0≤Y ∧ 0≤y ∧ y≤1/2 ∧ Y≤c1Q G r ∧ c1D G r v=Y*y) ∧
      ((Y≤82/100 ∧ y≤templateR-(115/1000)/(r:ℚ)) ∨
        (Y≤705/1000 ∧ y≤40/100) ∨ (Y≤54/100 ∧ y≤1/2))) :
    ((F.filter (v∈ ·)).card:ℚ)≤(41/100)*c1P G r := by
  let D : Finset (Fin n) := Finset.univ
  let J := forestH G (outsideClosed G D v) (2*(r:ℤ)-1)
  let H := forestH G (D.erase v) (2*(r:ℤ)-1)
  let P := c1P G r
  let Q := c1Q G r
  let a := c1T G r
  let Y := c1Sigma G r v
  let y := c1LinkMean G D r 1 v
  let u := 1/(r:ℚ)
  let c := degreeCutFactor u
  let F₁ := F.filter (v∈ ·)
  let F₀ := F.filter (v∉ ·)
  have hv : v∈D := Finset.mem_univ v
  have hA : IsAdmissible G D (2*(r:ℤ)) := by
    intro S hS
    exact (show (2*(r:ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have PP : 0<P := c1P_pos hG (by omega) hA
  have u0 : 0≤u := by dsimp [u]; positivity
  have u1 : u≤1/62 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have J0 : CoeffNN J := coeffNN_forestH hG (hA.outsideClosed hv)
  have H0 : CoeffNN H := coeffNN_forestH hG (hA.erase v)
  obtain ⟨s,hs0,hs1,hL,hR⟩ := vertex_portions_atomic_cross_cut hG hv (by omega) hm hF hI
  rw [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega] at hL hR
  change (F₁.card:ℚ)≤atomicQuotaMass J (r-1) r s at hL
  change (F₀.card:ℚ)≤atomicQuotaMass H r (r-1) (1-s) at hR
  have nF : (F₁.card:ℚ)+(F₀.card:ℚ)=F.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=F) (p:=(v∈ ·)))
  have S : s<2/3 := by
    by_contra! h
    have Z := degree_high_atomic_excluded hG (v:=v) (by omega : 5≤r) hm h hs1
    dsimp only at Z
    have q := Z (by exact av1) (fun ah => by change a<32/100 at ah; change 362/1000≤a at av0; linarith only [ah,av0])
      (fun _ => by
        change 1-(1/2-a)/(61234/100000)+53/(100*(r:ℚ))≤Q
        have W : templateQ0 a+(53/100)/(r:ℚ)≤Q := Q0
        unfold templateQ0 at W
        rw [show (53:ℚ)/(100*(r:ℚ))=(53/100)/(r:ℚ) by rw [div_div]]
        exact W)
    linarith only [hL,hR,nF,hSM,q]
  obtain ⟨⟨Y0,y0,y1,YQ,Dy⟩,rows⟩ := hrows
  obtain ⟨throughSmall,throughMid⟩ := degree_link_cut_bounds hG hr hA v
  have B : vertexMomentL G D v r X/P=Y*y := Dy
  by_cases small : s≤165/256
  · have R := hL.trans (((atomicQuotaMass_mono J0 (r-1) r) small).trans throughSmall)
    have R' := (div_le_div_of_nonneg_right R PP.le)
    change (F₁.card:ℚ)/P≤(1+c+c^2*(1+c)/2)*vertexMomentL G D v r X/P at R'
    rw [mul_div_assoc,B,mul_comm (1+c+c^2*(1+c)/2)] at R'
    have hnum := degree_small_cut_numeric u0 u1 Y0 y0 (by
      have Z : (115/1000:ℚ)*u=(115/1000)/(r:ℚ) := by
        dsimp only [u]
        ring
      rw [Z]
      exact rows)
    exact (div_le_iff₀ PP).mp (R'.trans hnum.le)
  · exfalso
    have M := hR.trans (((atomicQuotaMass_mono H0 r (r-1))
      (show 1-s≤91/256 by linarith only [lt_of_not_ge small])).trans
        (degree_phi_off_dyadic hG hv hr hA))
    have L := hL.trans (((atomicQuotaMass_mono J0 (r-1) r) S.le).trans throughMid)
    have T := div_le_div_of_nonneg_right (add_le_add M L) PP.le
    rw [add_comm (F₀.card:ℚ),nF,add_div,mul_div_assoc,mul_div_assoc,sub_div,B] at T
    change (F.card:ℚ)/P≤(147/100)*(a-c1E G r v)+(4/3+(35/100)/(r:ℚ))*(Y*y) at T
    have E := degree_link_second_normalized hG hr hA v
    change Y*(y^2-(151/1000)/(r:ℚ))≤c1E G r v at E
    have L' := mul_le_mul_of_nonneg_left E (by norm_num : (0:ℚ)≤147/100)
    have EQ : (147/100)*(a-Y*(y^2-(151/1000)/(r:ℚ)))+
        (4/3+(35/100)/(r:ℚ))*(Y*y)=(147/100)*a+Y*degreeCutBracket u y := by
      unfold degreeCutBracket u
      rw [div_eq_mul_inv (151/1000:ℚ),div_eq_mul_inv (35/100:ℚ),one_div]
      ring
    have mid : (F.card:ℚ)/P≤(147/100)*a+Y*degreeCutBracket u y := by
      rw [← EQ]
      linarith only [T,L']
    have Srows : (Y≤Q ∧ y≤templateR) ∨ (Y≤705/1000 ∧ y≤1/2) := by
      rcases rows with ⟨_,ys⟩|⟨Yb,_⟩|⟨Yb,_⟩
      · exact Or.inl ⟨YQ,ys.trans (sub_le_self _ (by positivity))⟩
      · exact Or.inr ⟨Yb,y1⟩
      · exact Or.inr ⟨Yb.trans (by norm_num),y1⟩
    have Qu : templateQ0 a+(53/100)*u≤Q := by
      have Z : (53/100:ℚ)*u=(53/100)/(r:ℚ) := by
        dsimp only [u]
        ring
      rw [Z]
      exact Q0
    have N := degree_middle_cut_numeric av0 av1 u0 u1 Qu Y0 y0 Srows
    have bad : Q<(F.card:ℚ)/P := div_lt_div_of_pos_right hSM PP
    linarith only [N,mid,bad,u0]

#print axioms degree_cap_of_link_rows

theorem tree_large_counterexample_degree_cap {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hcell : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r:ℚ)<F.card) (v : Fin n) :
    ((F.filter (v∈ ·)).card:ℚ)≤(41/100)*c1P G r := by
  obtain ⟨hr,ht,hu,_,hq0,hq1,hq2,_⟩ :=
    tree_large_counterexample_window hG r22 hm hcell root hF hI hBad
  let δ := matchingDelta (r:ℚ) (c1T G r)
  have ⟨low,mid,high⟩ := matching_delta_bounds (by exact_mod_cast hr) ht.le hu
  have DQ : c1Q G r≤1-δ := by
    have I : (44/100:ℚ)/(r:ℚ)≤(48/100)/(r:ℚ) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    dsimp only [δ,matchingDelta,matchingDeltaStar]
    linarith only [hq2,I]
  have hA : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    intro S hS
    exact (show (2*(r:ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have R : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have n3 : 3≤Fintype.card (Fin n) := by
    have H := IsTree_four_mul_le_card hG R
    omega
  obtain ⟨two,iso,deg,_⟩ := matching_support_sharp_caps hG hr hA low (mid.trans high.le) DQ ht.le
  have W := degree_graph_rows hG n3 hr hA low DQ hq1.le two iso deg v
  apply degree_cap_of_link_rows hG.isAcyclic hr hm _ hI hBad ht.le (hu.trans (sub_le_self _ (by positivity))) hq0 v W
  intro A h
  exact mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF A h).2,(hF A h).1⟩

#print axioms tree_large_counterexample_degree_cap

end HTTrees.Exterior
