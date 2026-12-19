module

public import HTTrees.C1RootAdapters
public import HTTrees.C1IsolateSurvival

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries ExactCover
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem c1Bisect_between (K M D ε : ℚ) (n : ℕ) {lo hi : ℚ} (h : lo≤hi) :
    lo≤c1Bisect K M D ε n lo hi ∧ c1Bisect K M D ε n lo hi≤hi := by
  induction n generalizing lo hi with
  | zero => exact ⟨h,le_rfl⟩
  | succ n ih =>
    rw [c1Bisect]
    dsimp only
    split
    · have R := ih (lo:=lo) (hi:=(lo+hi)/2) (by linarith)
      exact ⟨R.1,R.2.trans (by linarith)⟩
    · have R := ih (lo:=(lo+hi)/2) (hi:=hi) (by linarith)
      exact ⟨(by linarith only [R.1,h]),R.2⟩

theorem c1ReplayRoot_between (r j i : ℕ) : 0≤c1ReplayRoot r j i ∧ c1ReplayRoot r j i≤1/2 := by
  unfold c1ReplayRoot c1TailRoot c1FiniteRoot
  split <;> exact c1Bisect_between _ _ _ _ _ (by norm_num)

theorem forest_C1_link_basic_linear {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    ((2*r-1 : ℕ) : ℚ)*vertexMomentL G D v r X≤
      ((r-1 : ℕ) : ℚ)*vertexMomentL G D v r 1 ∧
    ((2*r-2 : ℕ) : ℚ)*vertexMomentL G D v r (X*X)≤
      ((r-2 : ℕ) : ℚ)*vertexMomentL G D v r X := by
  let J := outsideClosed G D v
  let H := forestH G J (2*(r : ℤ)-1)
  have hc : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hn : CoeffNN H := coeffNN_forestH hG (hm.outsideClosed hv)
  have F := phi_slice_weighted_first hn (k:=r-1) (M:=2*r-1) (by omega) (by omega)
  have N := phi_slice_weighted_first hn (k:=r-2) (M:=2*r-2) (by omega) (by omega)
  have S₀ := phi_X_mul (r-2) (2*r-2) H
  have S₁ := phi_X_mul (r-2) (2*r-2) (X*H)
  rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at S₀ S₁
  have W (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (f*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega),hc]
  rw [W 1,W X,W (X*X),one_mul,mul_assoc X X H,S₁]
  exact ⟨F,by rwa [S₀]⟩

#print axioms c1ReplayRoot_between
#print axioms forest_C1_link_basic_linear

end HTTrees.ForestAnalytic
