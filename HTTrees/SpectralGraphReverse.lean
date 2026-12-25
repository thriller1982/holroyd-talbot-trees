module

public import HTTrees.SpectralSupportCount
public import HTTrees.SpectralMarkedBound
public import HTTrees.ForestLowNormalizedCoefficients

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries ExactCover
open scoped BigOperators PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem scaleAt_mul_one_add_ratio_pow (m : ℤ) (i : ℕ) :
    scaleAt m*(1+ratio)^i=scaleAt (m-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,←mul_assoc,ih,scaleAt_mul_one_add_ratio]
    congr 1
    omega

theorem SpectralSupportChoice.forest_marked (S : SpectralSupportChoice G) (m : ℤ) :
    forestH G Finset.univ m =
      markedSeries (independentFaces G S.Y) Finset.card (fun E=>forestH G (S.residual E) (m-S.Y.card)) := by
  unfold forestH markedSeries
  rw [S.support_independence_series ratio,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  have hc : E.card  ≤  S.Y.card := Finset.card_le_card (mem_independentFaces.mp hE).1
  calc
    _ = (scaleAt m*ratio^E.card*(1+ratio)^(S.Y.card-E.card))*
      independenceSeries G (S.residual E) ratio := by ring
    _ = _ := by
      rw [scaleAt_mul_ratio_pow,mul_assoc (X^E.card),scaleAt_mul_one_add_ratio_pow]
      have C : ((S.Y.card-E.card:ℕ):ℤ)=(S.Y.card:ℤ)-(E.card:ℤ) := Int.ofNat_sub hc
      rw [C, show m-(E.card:ℤ)-((S.Y.card:ℤ)-(E.card:ℤ))=m-(S.Y.card:ℤ) by ring,mul_assoc]

theorem spectral_support_choice {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3 ≤ Fintype.card V) {p : ℕ} (hp : p  ≤  (supportVertices G).card) :
    ∃ S : SpectralSupportChoice G, S.Y.card=p := by
  classical
  obtain ⟨Y,hY,hc⟩ := Finset.exists_subset_card_eq hp
  have l (v : V) (hv : v∈Y) : ∃ w,LeafAt G w v := mem_supportVertices.mp (hY hv)
  let leaf (v : V) := if hv : v∈Y then Classical.choose (l v hv) else v
  have hl (v : V) (hv : v∈Y) : LeafAt G (leaf v) v := by
    dsimp [leaf]
    rw [dite_eq_left hv]
    exact Classical.choose_spec (l v hv)
  refine ⟨⟨Y,leaf,hl,fun v hv h=>?_⟩,hc⟩
  exact Finset.disjoint_left.mp (matching_support_leaf_disjoint hG hn) (hY h)
    (matching_leaves_mem.mpr ⟨v,hl v hv⟩)

/-- G8 with any number p of selected supports meeting the lower bound. -/
theorem spectral_graph_reverse_of_choice {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ}
    (hm : MinRankOn G Finset.univ (2*r)) (S : SpectralSupportChoice G) (hp : S.Y.card ≤ 2*r)
    (hPl : 16*(r:ℚ) ≤ 3*(Fintype.card V:ℚ)+2*(S.Y.card:ℚ)) :
    let n := (Fintype.card V:ℚ)
    let H := forestH G Finset.univ ((2*r:ℕ):ℤ)
    ∃ R₁ R₂ : ℚ⟦X⟧, CoeffNN R₁ ∧ CoeffNN R₂ ∧
      (C (n-2*r)+C (4*n-18*r)*X)*H-(1-X^2)*derivative H = R₁+(1-X)*R₂ := by
  intro n H
  let Y := S.Y
  let p := (Y.card:ℚ)
  let S₀ := independentFaces G Y
  let m := ((2*r:ℕ):ℤ)-(Y.card:ℤ)
  let P (E : Finset V) := forestH G (S.residual E) m
  have adm (E : Finset V) (hE : E∈S₀) : IsAdmissible G (S.residual E) m := by
    have H := S.residual_minRank hm hE
    have eq : m.toNat=2*r-Y.card := by dsimp [m]; omega
    simpa only [IsAdmissible,eq] using H
  have nn (E : Finset V) (hE : E∈S₀) : CoeffNN (P E) := coeffNN_forestH hG.isAcyclic (adm E hE)
  have mono (E : Finset V) (hE : E∈S₀) (x : V) (_hx : x∈E) : CoeffNN (P (E.erase x)-P E) := by
    have e : E.erase x∈S₀ := by
      obtain ⟨hEY,hEI⟩ := mem_independentFaces.mp hE
      exact mem_independentFaces.mpr ⟨(Finset.erase_subset _ _).trans hEY,hEI.mono (Finset.erase_subset _ _)⟩
    exact forestCoefficientComparison_of_acyclic hG.isAcyclic _ _ _
      (S.residual_mono (Finset.erase_subset _ _)) (adm _ hE) (adm _ e)
  have Ubound := marked_upper_bound G Y P nn mono
  let c := n-2*(r:ℚ)-p
  have rev (E : Finset V) (hE : E∈S₀) : CoeffNN (reverseDeficit c (P E)) := by
    have hc := S.residual_card_bound E
    have hcast : ((S.residual E).card:ℚ)+2*(Y.card:ℚ) ≤ n := by dsimp [n]; exact_mod_cast hc
    have e : ((S.residual E).card:ℚ)-(m:ℚ) ≤ c := by
      dsimp [m,c,p]
      push_cast
      linarith
    exact reverseDeficit_raise e (nn E hE) (forest_reverse_differential hG.isAcyclic _ (adm E hE))
  have delta : 0 ≤ 2*p+3*n-16*(r:ℚ) := by dsimp [p,n,Y]; linarith
  obtain ⟨R₁,R₂,h₁,h₂,eq⟩ := spectral_reverse_certificate S₀ Finset.card P c p _ delta nn rev Ubound
  have Z : H=markedSeries S₀ Finset.card P := S.forest_marked _
  refine ⟨R₁,R₂,h₁,h₂,?_⟩
  rw [← Z] at eq
  have E : c+p=n-2*(r:ℚ) := by dsimp [c]; ring
  have F : c-p+(2*p+3*n-16*(r:ℚ))=4*n-18*(r:ℚ) := by dsimp [c]; ring
  rwa [E,F] at eq

theorem spectral_graph_reverse {G : SimpleGraph V} (hG : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (hne : 4*r ≤ Fintype.card V)
    (hTwo : ∀ v,(leavesAt G Finset.univ v).card ≤ 2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 →
      ∀ w∈supportVertices G, ¬G.Adj v w) :
    let n := (Fintype.card V:ℚ)
    let H := forestH G Finset.univ ((2*r:ℕ):ℤ)
    ∃ R₁ R₂ : ℚ⟦X⟧, CoeffNN R₁ ∧ CoeffNN R₂ ∧
      (C (n-2*r)+C (4*n-18*r)*X)*H-(1-X^2)*derivative H = R₁+(1-X)*R₂ := by
  obtain ⟨S,hS⟩ := spectral_support_choice hG hn (min_le_right (2*r) (supportVertices G).card)
  apply spectral_graph_reverse_of_choice hG hm S
  · rw [hS]; exact min_le_left _ _
  rw [hS]
  have H := spectral_support_count hG hn root hm hTwo hNo
  have C := tree_core_card_le_three_excess hG (by omega) root hm
  have N : (4:ℚ)*r ≤ Fintype.card V := by exact_mod_cast hne
  rcases le_total (2*r) (supportVertices G).card with h|h
  · rw [min_eq_left h]; push_cast; linarith
  · rw [min_eq_right h]; linarith only [H,C]

#print axioms spectral_graph_reverse
end HTTrees.Exterior
