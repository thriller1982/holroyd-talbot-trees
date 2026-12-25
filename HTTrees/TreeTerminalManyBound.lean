module

public import HTTrees.TreeTerminalCoefficientBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem matching_terminal_mixture_bound (r k : ℕ) (hr : 62≤r) (hk : k=5∨k=6)
    (H : ℚ⟦X⟧) (hH : CoeffNN H) :
    phi (r-1) (2*r-1) (H*(X^2))≤matchingTerminalConstant k*
      phi (r-1) (2*r-1) (H*(X+(1-X)*(1+X)^k)) := by
  let c := matchingTerminalConstant k
  rw [phi_mixture (by omega : r-1≤2*r-1),phi_mixture (by omega : r-1≤2*r-1),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have I : i≤r-1 := by have H := Finset.mem_range.mp hi; omega
  have T := matching_choose_terminal_slice (K:=r-1-i) (B:=r) (k:=k) hr (by omega) hk
  rw [show r-1-i+r=2*r-1-i by omega] at T
  have P := mul_le_mul_of_nonneg_left T (hH i)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using P

theorem matching_many_terminal_bound {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {r k : ℕ} (hr : 62≤r) (hk : k=5∨k=6)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {v : V} (hv : v∈matchingCore G)
    (hb : k≤matchingTerminalCount G v) :
    c1E G r v≤matchingTerminalConstant k := by
  classical
  let J := outsideClosed G Finset.univ v
  let H := forestH G J ((2*r-1:ℕ):ℤ)
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq hb
  have R := matching_terminal_link_gain hG (by omega : 1≤r) hm hv S
    (fun s hs=>⟨(Finset.mem_inter.mp (hS hs)).2,(mem_fractionalNeighbors.mp (Finset.mem_inter.mp (hS hs)).1)⟩)
  change phi (r-1) (2*r-1) (H*(X+(1-X)*(1+X)^S.card))≤c1P G r at R
  rw [cS] at R
  have adm : IsAdmissible G J ((2*r-1:ℕ):ℤ) := by
    rw [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    exact hm.outsideClosed (Finset.mem_univ v)
  have B := matching_terminal_mixture_bound r k hr hk H (coeffNN_forestH hG.isAcyclic adm)
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have C : 0≤matchingTerminalConstant k := by unfold matchingTerminalConstant; split <;> norm_num
  have Q := B.trans (mul_le_mul_of_nonneg_left R C)
  have E : vertexMomentL G Finset.univ v r (X*X)=phi (r-1) (2*r-1) (H*(X^2)) := by
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega)]
    change phi (r-1) (2*r-1) ((X*X)*H)=_
    rw [pow_two,mul_comm (X*X) H]
  unfold c1E
  rw [E]
  apply (div_le_iff₀ P).mpr
  exact Q

#print axioms matching_terminal_mixture_bound
#print axioms matching_many_terminal_bound

end HTTrees.Exterior
