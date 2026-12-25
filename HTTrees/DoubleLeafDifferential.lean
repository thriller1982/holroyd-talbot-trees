module

public import HTTrees.DoubleLeafRank
public import HTTrees.ForestNormalizedDeletion

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- Every part of the first local differential reduction, conditional
only on the general induced-subforest coefficient comparison and on
the smaller forest induction hypothesis. -/
theorem adjacentLeafPair_differential {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hcomp : ForestCoefficientComparison G)
    {D : Finset V} {u v w x a : V} (h : AdjacentLeafPair G D u v w x) {m : ℤ}
    (hm : IsAdmissible G D m)
    (ha : a ∈ ((((D.erase u).erase w).erase v).erase x)) (hav : G.Adj a v)
    (hvleaf : ∀ y ∈ D, G.Adj v y → y ≠ x → ∀ z ∈ D, G.Adj y z → z = v)
    (ih : ∀ A ⊆ D, A.card < D.card → ∀ k : ℤ, IsAdmissible G A k →
      SmoothNN (differentialE ((A.card : ℚ)-k) (forestH G A k))) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) := by
  let E := (D.erase u).erase w
  let J := (E.erase v).erase x
  let P := forestH G E (m-1)
  let Q := forestH G J (m-1)
  have he (y : V) (hyD : y ∈ D) (hyu : y ≠ u) (hyw : y ≠ w) : y ∈ E :=
    Finset.mem_erase.mpr ⟨hyw,Finset.mem_erase.mpr ⟨hyu,hyD⟩⟩
  have hv : v ∈ E := he v h.mem_v h.leaf_v.ne.symm h.w_ne_v.symm
  have hx : x ∈ E := he x h.mem_x h.u_ne_x.symm h.leaf_x.ne.symm
  have hmEJ := h.admissible_erasures hm ha hav hvleaf
  have hmE : IsAdmissible G E (m-1) := by
    intro s hs
    have H := hmEJ.1 s hs
    omega
  have hmJ : IsAdmissible G J (m-1) := by
    intro s hs
    have H := hmEJ.2 s hs
    omega
  have hnE : E ⊆ D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hnJ : J ⊆ D := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hnE)
  have hcardE : E.card + 2 = D.card := by
    have H := Finset.card_erase_add_one h.mem_u
    have H' := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨h.u_ne_w.symm,h.mem_w⟩)
    change ((D.erase u).erase w).card + 2 = D.card
    omega
  have hcardJ : J.card + 4 = D.card := by
    have H := Finset.card_erase_add_one hv
    have H' := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨h.edge.ne.symm,hx⟩)
    change ((E.erase v).erase x).card + 4 = D.card
    omega
  have hP := ih E hnE (by omega : E.card < D.card) (m-1) hmE
  have hQ := ih J hnJ (by omega : J.card < D.card) (m-1) hmJ
  have hP' : (E.card : ℚ)-((m-1 : ℤ) : ℚ) = (D.card : ℚ)-m-1 := by
    have H : (E.card : ℚ) + 2 = D.card := by exact_mod_cast hcardE
    rw [Int.cast_sub,Int.cast_one]
    linarith
  have hQ' : (J.card : ℚ)-((m-1 : ℤ) : ℚ) = (D.card : ℚ)-m-3 := by
    have H : (J.card : ℚ) + 4 = D.card := by exact_mod_cast hcardJ
    rw [Int.cast_sub,Int.cast_one]
    linarith
  rw [hP'] at hP
  rw [hQ'] at hQ
  let B₀ := outsideClosed G E v
  let B₁ := outsideClosed G E x
  have hB₀ : B₀ ⊆ J := by
    intro y hy
    obtain ⟨hyE,hyv,hn⟩ := mem_outsideClosed.mp hy
    exact Finset.mem_erase.mpr ⟨fun e => hn (e.symm ▸ h.edge),Finset.mem_erase.mpr ⟨hyv,hyE⟩⟩
  have hB₁ : B₁ ⊆ J := by
    intro y hy
    obtain ⟨hyE,hyx,hn⟩ := mem_outsideClosed.mp hy
    exact Finset.mem_erase.mpr ⟨hyx,Finset.mem_erase.mpr ⟨fun e => hn (e.symm ▸ h.edge.symm),hyE⟩⟩
  let R₀ := forestH G B₀ ((m-1)-1)
  let R₁ := forestH G B₁ ((m-1)-1)
  have hC₀ := hcomp B₀ J ((m-1)-1) hB₀ (hmE.outsideClosed hv) hmJ.lower
  have hC₁ := hcomp B₁ J ((m-1)-1) hB₁ (hmE.outsideClosed hx) hmJ.lower
  rw [forestH_lower] at hC₀ hC₁
  have H : P = Q + X*R₀ + X*R₁ := by
    dsimp [P,Q,R₀,R₁,B₀,B₁,J]
    unfold forestH
    rw [independenceSeries_adjacent_split G E hv hx h.edge,mul_add,mul_add,
      ← mul_assoc,scaleAt_mul_ratio,mul_assoc]
    rw [← mul_assoc (scaleAt (m-1)) ratio,scaleAt_mul_ratio,mul_assoc]
  have HE : Q+C 2*ratio*Q-P = X*((Q*geom 1-R₀)+(Q*geom 1-R₁)) := by
    rw [H,ratio]
    simp only [map_ofNat]
    ring
  have hC : CoeffNN (Q+C 2*ratio*Q-P) := by
    rw [HE]
    exact coeffNN_X.mul (hC₀.add hC₁)
  rw [forestH_adjacent_leaf_pair h m]
  exact local_double_leaf _ P Q hP hQ (coeffNN_forestH hG hmJ) hC

#print axioms adjacentLeafPair_differential

end HTTrees.ForestAnalytic
