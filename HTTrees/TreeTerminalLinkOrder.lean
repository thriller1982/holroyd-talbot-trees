module

public import HTTrees.TreeTerminalSupportRatio
public import HTTrees.TreeTerminalSupportCounting

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

/-- The order-sensitive second link ratio uses the actual link order,
rather than only the coarser estimate by isolated vertices. -/
theorem matching_second_link_order {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    let J := outsideClosed G D v
    let y := vertexMomentL G D v r (X*X) / vertexMomentL G D v r X
    0<vertexMomentL G D v r X ∧
      c1MomentTest (2*r-2) ((J.card:ℚ)-(2*r-1)) (1/(4*((r:ℚ)-3))) y≤(r:ℚ)-2 := by
  let J := outsideClosed G D v
  let H := forestH G J (2*(r:ℤ)-1)
  have hc : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hmJ : IsAdmissible G J (2*(r : ℤ)-1) := hm.outsideClosed hv
  have hm' : MinRankOn G J (2*r-1) := by
    rw [← hc] at hmJ
    exact hmJ
  have Df := forest_differential hG J hmJ
  have pos : 0<phi (r-2) (2*r-2) H := by
    simpa only [hc] using (phi_forest_positive (m:=2*r-1) (k:=r-2) (M:=2*r-2) hG hm' (by omega))
  have V (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (f*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega),hc]
  have F := c1Moment_differential (H:=H) (coeffNN_forestH hG hmJ)
    (k:=r-2) (B:=r) (by omega) (by omega) Df (by simpa only [show r-2+r=2*r-2 by omega] using pos)
  dsimp only at F
  rw [show r-2+r=2*r-2 by omega,
    show ((r-2 : ℕ) : ℚ)-1=(r : ℚ)-3 by push_cast [Nat.cast_sub (by omega : 2≤r)]; ring] at F
  have S₀ := phi_X_mul (r-2) (2*r-2) H
  have S₁ := phi_X_mul (r-2) (2*r-2) (X*H)
  rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at S₀ S₁
  rw [← S₀,← S₁,← mul_assoc,← V,← V] at F
  change _ ∧ _
  refine ⟨by rwa [V,S₀],?_⟩
  unfold c1MomentTest
  push_cast [Nat.cast_sub (show 2≤2*r by omega),Nat.cast_sub (show 2≤r by omega)] at F
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_one] using F

theorem matching_terminal_link_ratio {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ)))
    (hn : 4*r≤n) (hn' : (n:ℚ)≤4441/1000*(r:ℚ)) {v : Fin n}
    (hJ : (outsideClosed G Finset.univ v).card+3=n) :
    c1E G r v<matchingTerminalRatio (r:ℚ) ((n:ℚ)-4*r)*c1D G r v := by
  let ξ := (n:ℚ)-4*r
  let y := vertexMomentL G Finset.univ v r (X*X) / vertexMomentL G Finset.univ v r X
  have rq : (62:ℚ)≤r := by exact_mod_cast hr
  have nc : (4:ℚ)*r≤n := by exact_mod_cast hn
  have cq : (((outsideClosed G Finset.univ v).card:ℕ):ℚ)+3=n := by exact_mod_cast hJ
  have e0 : 0≤1/(4*((r:ℚ)-3)) := div_nonneg (by norm_num) (by linarith)
  obtain ⟨pos,eq⟩ := matching_second_link_order hG (Finset.mem_univ v) (by omega) hm
  obtain ⟨wl,test⟩ := matching_terminal_ratio_test rq (ξ:=ξ) (by dsimp [ξ]; linarith) (by dsimp [ξ]; linarith)
  have Y := (forest_C1_link_means hG (Finset.mem_univ v) (by omega) hm).2.2
  change y≤1/2 at Y
  have Q : c1MomentTest (2*r-2) (2*r+ξ-2) (1/(4*((r:ℚ)-3))) y≤(r:ℚ)-2 := by
    change c1MomentTest (2*r-2) (((outsideClosed G Finset.univ v).card:ℚ)-(2*r-1))
      (1/(4*((r:ℚ)-3))) y≤(r:ℚ)-2 at eq
    rw [show (((outsideClosed G Finset.univ v).card:ℚ)-(2*r-1))=2*r+ξ-2 by dsimp [ξ]; linarith only [cq]] at eq
    exact eq
  have R := c1MomentTest_above_gives_upper (hD:=by dsimp [ξ]; linarith) (hM:=by dsimp [ξ]; linarith) (hε:=e0)
    wl Y Q test
  have p := c1P_pos hG (by omega : 0<r) hm
  dsimp only [c1D,c1E]
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right ((div_lt_iff₀ pos).mp R) p

#print axioms matching_second_link_order
#print axioms matching_terminal_link_ratio

end HTTrees.Exterior
