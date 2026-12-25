module

public import HTTrees.C1MomentDifferential
public import HTTrees.ForestVertexMeanBound
public import HTTrees.CentralQuotaForest

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries ExactCover
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem phi_forest_positive {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {m k M : ℕ} (hm : IsAdmissible G D m) (hk : k≤M) :
    0<phi k M (forestH G D m) := by
  have E : ((M.choose k) : ℚ)≤phi k M (forestH G D m) := by
    have H := coeffNN_forestH hG hm
    have h0 := forestH_coeff_zero_nat G D m
    unfold phi
    have J := Finset.single_le_sum (f:=fun i => coeff i (forestH G D m) * ((M-i).choose (k-i) : ℚ))
      (s:=Finset.range (k+1)) (fun i _ => mul_nonneg (H i) (by positivity)) (a:=0) (by simp)
    simpa [h0] using J
  exact (show (0:ℚ)<(M.choose k : ℚ) by exact_mod_cast Nat.choose_pos hk).trans_le E

/-- The nonisolated order bound supplies the same C3 differential
parameter to both link ratios, normalized at the link's true depth. -/
theorem forest_C1_link_ratio {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    let J := outsideClosed G D v
    let h : ℚ := max (2*(r : ℚ)-1-(isolatedOn G J).card) 0
    let first := vertexMomentL G D v r X / vertexMomentL G D v r 1
    let next := vertexMomentL G D v r (X*X) / vertexMomentL G D v r X
    ((2*r-1 : ℕ) : ℚ)*first+h*c1MomentGain (1/(4*((r : ℚ)-2))) first≤(r-1 : ℕ) ∧
    ((2*r-2 : ℕ) : ℚ)*next+h*c1MomentGain (1/(4*((r : ℚ)-3))) next≤(r-2 : ℕ) := by
  let J := outsideClosed G D v
  let H := forestH G J (2*(r : ℤ)-1)
  let h : ℚ := max (2*(r : ℚ)-1-(isolatedOn G J).card) 0
  have hmJ : IsAdmissible G J (2*(r : ℤ)-1) := hm.outsideClosed hv
  have hc : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hm' : MinRankOn G J (2*r-1) := by
    rw [← hc] at hmJ
    exact hmJ
  have hsize := forest_card_add_isolated_ge hG hm'
  have hmain : 2*r-1≤J.card := by
    obtain ⟨A,hA⟩ := exists_maximalIn G J
    exact (hm' A hA).trans (Finset.card_le_card hA.1)
  have he : h≤(J.card : ℚ)-(2*(r : ℤ)-1 : ℤ) := by
    have h₀ : (2*(2*r-1 : ℕ) : ℚ)≤(J.card : ℚ)+(isolatedOn G J).card := by exact_mod_cast hsize
    have h₁ : ((2*r-1 : ℕ) : ℚ)≤J.card := by exact_mod_cast hmain
    have h₂ : ((2*r-1 : ℕ) : ℚ)=2*(r : ℚ)-1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    dsimp only [h]
    push_cast
    exact max_le (by rw [h₂] at h₀; linarith) (by rw [h₂] at h₁; linarith)
  have PE : SmoothNN (differentialE h H) := forest_differential_lower hG J hmJ he
  have ph (k : ℕ) (hk : k≤r) : 0<phi k (k+r) H := by
    rw [← hc] at hmJ
    have E := phi_forest_positive (m:=2*r-1) (k:=k) (M:=k+r) hG hmJ (by omega)
    simpa only [hc] using E
  have V (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (f*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega),hc]
  have F := c1Moment_differential (H:=H) (coeffNN_forestH hG hmJ)
    (k:=r-1) (B:=r) (by omega) (by omega) PE (ph (r-1) (by omega))
  have N := c1Moment_differential (H:=H) (coeffNN_forestH hG hmJ)
    (k:=r-2) (B:=r) (by omega) (by omega) PE (ph (r-2) (by omega))
  dsimp only at F N
  rw [show r-1+r=2*r-1 by omega,show ((r-1 : ℕ) : ℚ)-1=(r : ℚ)-2 by push_cast [Nat.cast_sub (by omega : 1≤r)]; ring] at F
  rw [show r-2+r=2*r-2 by omega,show ((r-2 : ℕ) : ℚ)-1=(r : ℚ)-3 by push_cast [Nat.cast_sub (by omega : 2≤r)]; ring] at N
  change _ ∧ _
  constructor
  · rw [V 1,V X,one_mul]
    exact F
  · rw [V X,V (X*X),mul_assoc]
    have S₀ := phi_X_mul (r-2) (2*r-2) H
    have S₁ := phi_X_mul (r-2) (2*r-2) (X*H)
    rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at S₀ S₁
    rw [S₀,S₁]
    exact N

#print axioms forest_C1_link_ratio

end HTTrees.ForestAnalytic
