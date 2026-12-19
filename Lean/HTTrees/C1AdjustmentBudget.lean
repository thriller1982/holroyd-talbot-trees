module

public import HTTrees.C1SupportMassBudget
public import HTTrees.C1Bisection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_core_adjustment_pointwise {d e Y H E R U W : ℚ}
    (hR : 0<R) (hd : 0≤d) (hH : 0≤H)
    (hD : d≤H*Y) (hE : e≤E*d) (hY : Y≤U)
    (hW : max 0 (E/R-1)*H*U≤W) :
    max d (e/R)-d≤W := by
  have E₀ : e/R≤(E/R)*d := by
    apply (div_le_iff₀ hR).mpr
    convert hE using 1
    rw [mul_right_comm,div_mul_cancel₀ _ (ne_of_gt hR)]
  have L : (E/R)*d-d≤max 0 (E/R-1)*d := by
    have H := mul_le_mul_of_nonneg_right (le_max_right 0 (E/R-1)) hd
    linarith only [H]
  have F : max d (e/R)-d≤max 0 (E/R-1)*d := by
    rw [sub_le_iff_le_add]
    apply max_le
    · have h := mul_nonneg (le_max_left 0 (E/R-1)) hd
      linarith
    · linarith only [L,E₀]
  apply F.trans
  rw [mul_assoc] at hW
  exact (mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left hY hH))
    (le_max_left 0 (E/R-1))).trans hW

theorem c1_weight_sum_bound {G : SimpleGraph V} {r : ℕ} (hr : 0<r) (hP : 0<c1P G r)
    (C : Finset V) {R W mass : ℚ}
    (hW : 0≤W) (hmass : 0<mass) (hT : c1T G r≤1)
    (hC : ∑ v∈C,((isolatedOn G (outsideClosed G Finset.univ v)).card-2)≤(c1TreeLeaves G).card)
    (hLeaf : ((c1TreeLeaves G).card : ℚ)*mass≤((r-1 : ℕ) : ℚ)+c1T G r)
    (hLow : ∀ v∉C, max (c1D G r v) (c1E G r v/R)=c1D G r v)
    (hHigh : ∀ v∈C,max (c1D G r v) (c1E G r v/R)-c1D G r v≤
      (W/r)*(((isolatedOn G (outsideClosed G Finset.univ v)).card-2 : ℕ) : ℚ)) :
    ∑ v,max (c1D G r v) (c1E G r v/R) ≤ ((r-1 : ℕ) : ℚ)+c1T G r + W/mass := by
  classical
  let A (v : V) := max (c1D G r v) (c1E G r v/R)
  let L : ℚ := (c1TreeLeaves G).card
  let I (v : V) : ℕ := (isolatedOn G (outsideClosed G Finset.univ v)).card-2
  have hCq : ∑ v∈C,(I v : ℚ)≤L := by
    have K : ∑ v∈C,I v≤(c1TreeLeaves G).card := hC
    dsimp only [L]
    exact_mod_cast K
  have hrq : (0 : ℚ)<r := by exact_mod_cast hr
  have rC : ((r-1 : ℕ) : ℚ)=(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have B : (W/r)*L≤W/mass := by
    have E : L*mass≤(r : ℚ) := by rw [rC] at hLeaf; linarith only [hLeaf,hT]
    have F := mul_le_mul_of_nonneg_left E hW
    apply (le_div_iff₀ hmass).mpr
    rw [mul_assoc,div_mul_eq_mul_div]
    exact (div_le_iff₀ hrq).mpr F
  have E₀ : ∑ v,(A v-c1D G r v)=∑ v∈C,(A v-c1D G r v) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    exact sub_eq_zero.mpr (hLow v hv)
  have E₁ : ∑ v,(A v-c1D G r v)≤W/mass := by
    rw [E₀]
    calc
      _ ≤∑ v∈C,(W/r)*(I v : ℚ) := Finset.sum_le_sum hHigh
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hCq (div_nonneg hW hrq.le)).trans B
  rw [Finset.sum_sub_distrib,c1_sum_d hr hP] at E₁
  linarith only [E₁]

theorem c1_contradiction_from_adjustment_and_C15 {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hr : 0<r) (hm : MinRankOn G Finset.univ (2*r))
    (hP : 0<c1P G r) {Δ R W : ℚ} (hR : 0<R) (hR' : R≤1)
    (hq : c1Q G r≤1-Δ) (C : Finset V)
    (hW : 0≤W) (hT : c1T G r≤1) :
    let m := (c1T G r+(1-R)*Δ)/2
    let mass := c1T G r+(1/2-R)*Δ
    let A (v : V) := max (c1D G r v) (c1E G r v/R)
    0<m → 0<mass →
    (∑ v∈C,((isolatedOn G (outsideClosed G Finset.univ v)).card-2)≤(c1TreeLeaves G).card) →
    (((c1TreeLeaves G).card : ℚ)*mass≤((r-1 : ℕ) : ℚ)+c1T G r) →
    (∀ v∉C, A v=c1D G r v) →
    (∀ v∈C,A v-c1D G r v≤(W/r)*(((isolatedOn G (outsideClosed G Finset.univ v)).card-2 : ℕ) : ℚ)) →
    (((r-1 : ℕ) : ℚ)+c1T G r+W/mass<(2*r : ℕ)*(2*m)) →
    (∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
       G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m) →
    False := by
  let m := (c1T G r+(1-R)*Δ)/2
  let mass := c1T G r+(1/2-R)*Δ
  let A (v : V) := max (c1D G r v) (c1E G r v/R)
  change 0<m → 0<mass → _ → _ → _ → _ →
    (((r-1 : ℕ) : ℚ)+c1T G r+W/mass<(2*r : ℕ)*(2*m)) → _ → False
  intro hm0 hmass hC hLeaf hLow hHigh hC13 hOrder
  have E := c1_weight_sum_bound hr hP C hW hmass hT hC hLeaf hLow hHigh
  have H := (c1_closed_budget_of_small_stars hG hr hm hP hR hR' hq).1
  have hAdm : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro s hs
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm s hs
  have B0 (v : V) : 0≤A v := (div_nonneg
      (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) hr hAdm coeffNN_X) hP.le).trans (le_max_left _ _)
  have L := tree_C1_clipping_bound hG root hm A hm0 B0 (fun v => by
    rw [show 2*m=c1T G r+(1-R)*Δ by dsimp only [m]; ring]
    exact H v) hOrder
  exact (not_lt_of_ge L) (E.trans_lt hC13)

#print axioms c1_contradiction_from_adjustment_and_C15
#print axioms c1_core_adjustment_pointwise
#print axioms c1_weight_sum_bound

end HTTrees.Exterior
