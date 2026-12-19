module

public import HTTrees.TreeJ8ForestMixture

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Turn the two actual cross cuts into normalized J5 box rows,
including the total-rank inequality. -/
theorem j5_box_rank_rows {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) (F : Finset (Finset V)) (a b : V → ℚ)
    {P B s t : ℚ} (hP : 0<P) (hB : B≤(F.card:ℚ)/P)
    {d p q u v : ℕ} (dd : d≤12) (pd : p≤2^d) (qd : q≤2^d) (ud : u≤2^d) (vd : v≤2^d)
    (sp : s≤(p:ℚ)/2^d) (tq : t≤(q:ℚ)/2^d)
    (su : 1-s≤(u:ℚ)/2^d) (tv : 1-t≤(v:ℚ)/2^d) :
    let U := faceSpan (K:=ℚ) F
    let S := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let x₁ : ℚ := Module.finrank ℚ (S.map (contraction b))
    let x₂ : ℚ := Module.finrank ℚ (CycleSpace (contraction b) S)
    let w₀ : ℚ := Module.finrank ℚ (CycleSpace (contraction b) W)
    let w₁ : ℚ := Module.finrank ℚ (W.map (contraction b))
    let H := forestH G D (2*r:ℤ)
    x₁≤atomicQuotaMass H (r-2) r s →
    x₂≤atomicQuotaMass H (r-1) (r-1) t →
    w₀≤atomicQuotaMass H r (r-2) (1-s) →
    w₁≤atomicQuotaMass H (r-1) (r-1) (1-t) →
    x₁/P≤momentL G D r (X^2*initialGridPoly d p)/P ∧
    x₂/P≤momentL G D r (X*(1-X)*initialGridPoly d q)/P ∧
    B≤x₁/P+x₂/P+momentL G D r ((1-X)^2*initialGridPoly d u)/P+
      momentL G D r (X*(1-X)*initialGridPoly d v)/P := by
  dsimp only
  intro hx₁ hx₂ hw₀ hw₁
  obtain ⟨A,C,E,T⟩ :=
    second_band_box_capacities hG hr hm hx₁ hx₂ hw₀ hw₁ dd pd qd ud vd sp tq su tv
  refine ⟨div_le_div_of_nonneg_right A hP.le, div_le_div_of_nonneg_right C hP.le, ?_⟩
  have E' := div_le_div_of_nonneg_right E hP.le
  have T' := div_le_div_of_nonneg_right T hP.le
  have Dm := contracted_parts_dimension F a b
  have Dq := congrArg (fun z : ℕ => (z:ℚ)/P) Dm
  simp only [Nat.cast_add,add_div] at Dq
  linarith only [hB,Dq,E',T']

#print axioms j5_box_rank_rows

end HTTrees.Exterior
