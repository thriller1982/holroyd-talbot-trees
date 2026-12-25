module

public import HTTrees.TreeBranchMomentBounds
public import HTTrees.ForestShiftedCoefficientCompare
public import HTTrees.TreeLeafCompression

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

/-- A support with a private leaf can be removed at a cost of at most
one third in the shifted coefficient that measures the next hit. -/
theorem forest_support_survival {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {u y : V} (hu : u∈D) (hy : y∈leavesAt G D u)
    {k : ℕ} (hk : 0<k) (hm : IsAdmissible G D (2*(k : ℤ)+1)) :
    2*domainMoment G D (k+1) X≤3*domainMoment G (D.erase u) (k+1) X := by
  let L := outsideClosed G D u
  let W := (D.erase u).erase y
  let Z (D : Finset V) := independenceSeries G D (X : ℚ⟦X⟧)
  have hL : IsAdmissible G L ((2*k : ℕ) : ℤ) := by
    have H := hm.outsideClosed hu
    rw [show ((2*k : ℕ) : ℤ)=2*(k : ℤ)+1-1 by omega]
    exact H
  have H := phi_mix_X_le_half (k:=k) (B:=k) (S:=forestH G L (2*k : ℕ))
    (coeffNN_forestH hG hL) le_rfl hk
  rw [show k+k=2*k by omega,mul_comm X,forest_phi_actual_coeff G L (by omega),
    ← one_mul (forestH G L (2*k : ℕ)),mul_comm 1,
    forest_phi_actual_coeff G L (by omega),map_one,mul_one] at H
  have a : L⊆W := by
    intro x h
    obtain ⟨hD,hne,hno⟩ := mem_outsideClosed.mp h
    have adj := (mem_leavesAt.mp hy).2.1.symm
    exact Finset.mem_erase.mpr ⟨fun hxy => hno (hxy ▸ adj),Finset.mem_erase.mpr ⟨hne,hD⟩⟩
  have hmZ : coeff k (Z L)≤coeff k (Z W) := coeff_independenceSeries_mono a k
  have Zsplit : Z D=(1+X)*Z W+X*Z L :=
    independenceSeries_leaf_neighbor G D (mem_leavesAt.mp hy).1 hu
      (mem_leavesAt.mp hy).2.1 (mem_leavesAt.mp hy).2.2 X
  have Zabs : Z (D.erase u)=(1+X)*Z W := by
    have h := mem_leavesAt.mp hy
    exact independenceSeries_isolated G _ (Finset.mem_erase.mpr ⟨h.2.1.ne,h.1⟩)
      (fun z hz hadj => (Finset.mem_erase.mp hz).1 (h.2.2 z (Finset.mem_erase.mp hz).2 hadj)) X
  have Zmul : ((1+X)*Z W)*ForestAnalytic.toZ=X*Z W := by
    rw [show ((1+X)*Z W)*ForestAnalytic.toZ=((1+X)*ForestAnalytic.toZ)*Z W by ring,toZ_cancel]
  unfold domainMoment
  rw [momentSubst_X]
  change 2*coeff (k+1) (Z D*ForestAnalytic.toZ)≤3*coeff (k+1) (Z (D.erase u)*ForestAnalytic.toZ)
  rw [Zsplit,Zabs,add_mul,Zmul,mul_assoc X,map_add,coeff_succ_X_mul,coeff_succ_X_mul]
  rw [momentSubst_X] at H
  linarith only [H,hmZ]

private theorem neighbor_nonadj {G : SimpleGraph V} (hG : G.IsTree)
    {v x w : V} (hx : G.Adj v x) (hw : G.Adj v w) : ¬ G.Adj x w := by
  intro h
  rcases hG.dist_eq_dist_add_one_of_adj v h with E|E <;>
    simp [SimpleGraph.dist_eq_one_iff_adj.mpr hx,SimpleGraph.dist_eq_one_iff_adj.mpr hw] at E

/-- Removing an arbitrary list of other support neighbours preserves
minimum rank and gives the exact multiplicative survival bound. -/
theorem tree_support_prefix_survival {G : SimpleGraph V} (hG : G.IsTree)
    {v x : V} (hx : G.Adj v x) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (S : Finset V)
    (hS : ∀ w∈S, G.Adj v w ∧ w ≠ x ∧ ∃ y : V, LeafAt G y w ∧ y ≠ v) :
    let D := outsideClosed G Finset.univ x
    IsAdmissible G (D \ S) (2*(r : ℤ)-1) ∧
    (2/3 : ℚ)^S.card*domainMoment G D (r-1) X≤domainMoment G (D \ S) (r-1) X := by
  classical
  let D := outsideClosed G Finset.univ x
  change IsAdmissible G (D \ S) (2*(r : ℤ)-1) ∧ _
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sdiff_empty,Finset.card_empty,pow_zero,one_mul,le_refl,and_true]
    exact hm.outsideClosed (Finset.mem_univ x)
  | @insert w S hw ih =>
    obtain ⟨hwv,hwx,y,hy,hyv⟩ := hS w (Finset.mem_insert_self _ _)
    obtain ⟨hAd,hLe⟩ := ih (fun z hz => hS z (Finset.mem_insert_of_mem hz))
    have hwD : w∈D \ S := Finset.mem_sdiff.mpr
      ⟨mem_outsideClosed.mpr ⟨Finset.mem_univ _,hwx,neighbor_nonadj hG hx hwv⟩,hw⟩
    have hyD : y∈D \ S := by
      refine Finset.mem_sdiff.mpr ⟨mem_outsideClosed.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
      · intro h
        have E : G.Adj x w := by simpa [h] using hy.1
        exact neighbor_nonadj hG hx hwv E
      · intro h
        exact hwx (hy.2 x h.symm).symm
      · intro h
        exact hwv.ne (hy.2 v (hS y (Finset.mem_insert_of_mem h)).1.symm)
    have hY : y∈leavesAt G (D \ S) w := mem_leavesAt.mpr ⟨hyD,hy.1,fun z _ => hy.2 z⟩
    have DE : D \ insert w S=(D \ S).erase w := by ext z; simp [and_assoc,and_left_comm]
    have hR : IsAdmissible G ((D \ S).erase w) (2*(r : ℤ)-1) := by
      exact hAd.erase_support hyD hy.1 (fun z _ hz => hy.2 z hz)
    have hs : IsAdmissible G (D \ S) (2*((r-2 : ℕ) : ℤ)+1) := by
      have E := hAd.lower.lower
      rwa [show 2*(r : ℤ)-1-1-1=2*((r-2 : ℕ) : ℤ)+1 by omega] at E
    have H := forest_support_survival hG.isAcyclic hwD hY (k:=r-2) (by omega) hs
    rw [show r-2+1=r-1 by omega] at H
    rw [DE,Finset.card_insert_of_notMem hw,pow_succ]
    refine ⟨hR,?_⟩
    have L := mul_le_mul_of_nonneg_right hLe (show (0:ℚ)≤2/3 by norm_num)
    linarith only [H,L]

#print axioms forest_support_survival
#print axioms tree_support_prefix_survival

end HTTrees.Exterior
