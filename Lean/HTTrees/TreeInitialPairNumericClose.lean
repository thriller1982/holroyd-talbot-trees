module

public import HTTrees.TreeInitialPairGridAlgebra
public import HTTrees.TreeInitialPairPrefixEnvelope

@[expose] public section

namespace HTTrees.Exterior

/-- Entire finite arithmetic of the initial pair, with the input row
written in the original normalized graph moments. -/
theorem initial_pair_numeric_close (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z))
    {a a₃ l l₂ w h m X Y : ℚ}
    (a0 : 362/1000≤a) (a1 : a≤pairA z) (a3 : (76/100)*a-147/1000≤a₃)
    (l0 : pairL0 z≤l) (l1 : l≤pairLu z) (l2u : l₂≤(388/1000)*l)
    (l2l : (76/100)*l-(147/1000)*pairJ z≤l₂)
    (XX : X≤max (a+pairJ z-2*l+(253/1000)*(pairJ z+pairB z-pairC z)-(l-l₂)) (41/100-h+l))
    (YY : Y≤max (a-pairJ z+pairDelta z) (h+l₂))
    (bad : 1-pairC z<m+h+X)
    (cut :
      (∃ n : ℕ, 1≤n ∧ n≤256 ∧
        let u := pairGridU false n
        let v := pairGridV false n
        w≤pairJ z+(pairJ z-l)*u+pairEps ∧ h≤l+(l-l₂)*u ∧
        (2 < n → m≤1-a-pairJ z+l-(1-2*a-pairJ z+2*l+a₃-l₂)*v+pairEps)) ∨
      (∃ n : ℕ, 1≤n ∧ n≤256 ∧
        let u := pairGridU true n
        let v := pairGridV true n
        h≤2*l-l₂+(pairJ z-2*l+l₂)*u ∧ m≤(a-a₃-l+l₂)*(1-v)+pairEps)) :
    w+Y<486/1000 := by
  have B0 : pairD0 z≤1-2*a-pairJ z+2*l+a₃-l₂ := by
    unfold pairD0
    linarith only [a1,a3,l0,l2u]
  have DS : (253/1000)*(pairJ z+pairB z-pairC z)-(l-l₂)≤pairDelta z := by
    unfold pairDelta
    linarith only [l0,l2u]
  rcases cut with ⟨n,n0,n1,wh,hh,mh⟩|⟨n,n0,n1,hh,mh⟩
  · have U : 0≤pairGridU false n ∧ pairGridU false n≤1 :=
      pair_grid_cdf_bounds (a:=0) (d:=8) (i:=1) (j:=1) (z:=n) (by decide) (by decide)
    have V : 0≤pairGridV false n := by
      unfold pairGridV
      simp only [Bool.false_eq_true,ite_false]
      exact sub_nonneg.mpr (pair_grid_cdf_bounds (a:=2) (d:=8) (i:=1) (j:=1)
        (z:=min 256 (257-n)) (by decide) (by decide)).2
    have H := pair_grid_first_algebra z (m:=m) (v:=pairGridV false n) a0 a1 U.1 U.2 l0 l1 l2u wh hh XX YY
    apply pair_grid_finish_first n0 n1 z hC hB hJ hU H.1
    intro N
    have A := mul_le_mul_of_nonneg_right B0 V
    have E := mh N
    exact bad.trans_le (H.2 (by linarith only [A,E]))
  · have U : 0≤pairGridU true n :=
      (pair_grid_cdf_bounds (a:=0) (d:=8) (i:=0) (j:=2) (z:=n) (by decide) (by decide)).1
    have V : 0≤pairGridV true n ∧ pairGridV true n≤1 := by
      unfold pairGridV
      simp only [Bool.true_eq,ite_true,ite_eq_left True.intro]
      have N := pair_grid_cdf_bounds (a:=2) (d:=8) (i:=2) (j:=0)
        (z:=min 256 (257-n)) (by decide) (by decide)
      exact ⟨sub_nonneg.mpr N.2,by linarith only [N.1]⟩
    have X' : X≤max (a+pairJ z-2*l+pairDelta z) (41/100-h+l) := by
      apply XX.trans
      exact max_le_max (by linarith only [DS]) le_rfl
    have H := pair_grid_last_algebra z a1 a3 U V.1 V.2 l0 l1 l2u l2l hh mh X'
    exact (pair_grid_finish_last n0 n1 z hC hB hJ hU (bad.trans_le H)).elim

#print axioms initial_pair_numeric_close

end HTTrees.Exterior
