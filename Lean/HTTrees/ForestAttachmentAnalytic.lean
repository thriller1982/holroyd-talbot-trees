module

public import HTTrees.ForestAttachment
public import HTTrees.ForestArmMixed

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- At fixed graph attachment data, combine the parent series and the
mixed-arm estimate. Both graph decompositions are explicit premises. -/
theorem mixed_attached_forest {G : SimpleGraph V} (hG : G.IsAcyclic)
    (hc : ForestCoefficientComparison G) (D A B J : Finset V)
    {x z : V} (hx : x ∈ D) (hz : z ∈ J)
    (hErase : D.erase x = A∪J) (hClosed : outsideClosed G D x = B∪(J.erase z))
    (hBA : B ⊆ A) (hAJ : Disjoint A J)
    (hAdj : ∀ a ∈ A, ∀ b ∈ J, ¬ G.Adj a b)
    (s : Finset ι) (k : ι → ArmKind) (hs : s.Nonempty)
    (a m : ℤ) (hm : IsAdmissible G J m)
    (hA : forestH G A a = ∏ i ∈ s,(k i).P) (hB : forestH G B a = ∏ i ∈ s,(k i).R)
    (hindex : (∑ i ∈ s,((k i).rIndex+1)) = (A.card : ℚ)-a)
    (hEP : SmoothNN (differentialE ((J.card : ℚ)-m) (forestH G J m)))
    (hEQ : SmoothNN (differentialE ((J.card : ℚ)-m) (forestH G (J.erase z) (m-1)))) :
    SmoothNN (differentialE ((D.card : ℚ)-((a+m : ℤ) : ℚ)) (forestH G D (a+m))) := by
  let P := forestH G J m
  let Q := forestH G (J.erase z) (m-1)
  let R := forestH G (outsideClosed G J z) (m-1)
  let n : ℚ := (J.card : ℚ)-m
  let h : ℚ := (D.card : ℚ)-((a+m : ℤ) : ℚ)
  have hc' := Finset.card_erase_add_one hx
  rw [hErase,Finset.card_union_of_disjoint hAJ] at hc'
  have hcQ : (A.card : ℚ)+(J.card : ℚ)+1 = D.card := by exact_mod_cast hc'
  have hi : (∑ i ∈ s,((k i).rIndex+1)) + n = h-1 := by
    dsimp only [n,h]
    rw [hindex,Int.cast_add]
    linarith
  have hpdata := parent_forest_terms hG hc hz hm
  change P = (1-X)*Q+X*R ∧ CoeffNN (Q-R) ∧ CoeffNN (Q-P) ∧
    SmoothNN (P-C (1-rho)*Q) at hpdata
  have haEq : forestH G D (a+m) =
      (∏ i ∈ s,(k i).P)*P + X*(∏ i ∈ s,(k i).R)*Q :=
    calc
      _ = forestH G A a*P + (X*forestH G B a)*Q :=
        forest_attachment_series G D A B J hx hErase hClosed hBA hAJ hAdj a m
      _ = _ := by rw [hA, hB]
  have hw := mixed_arm_differential s k h hs P Q R n hi hpdata.1
    (coeffNN_forestH hG hm) (coeffNN_forestH hG (hm.erase z))
    (coeffNN_forestH hG (hm.outsideClosed hz)) hpdata.2.1 hEP hEQ
  exact (congrArg (fun T => SmoothNN (differentialE h T)) haEq).mpr hw

#print axioms mixed_attached_forest

end HTTrees.ForestAnalytic
