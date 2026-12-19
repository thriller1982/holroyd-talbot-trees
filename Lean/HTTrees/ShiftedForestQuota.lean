module

public import HTTrees.ShiftedQuotaWeights
public import HTTrees.ForestRelativeCoefficients

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem shiftedFaceSum_degreeSum {R : Type*} [CommSemiring R] (P : Finset (Finset ℕ))
    (x : R) (N : ℕ) (hN : ∀ A ∈ P,A.card<N) :
    (∑ A ∈ P,x^A.card) = ∑ i ∈ Finset.range N,(shiftedRank P i).card • x^i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=P) (t:=Finset.range N) (g:=Finset.card) (fun A hA => Finset.mem_range.mpr (hN A hA))]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ A ∈ shiftedRank P i,x^A.card) = _
  rw [show (∑ A ∈ shiftedRank P i,x^A.card) = ∑ _A ∈ shiftedRank P i,x^i from
    Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_filter.mp hA).2]),Finset.sum_const]

/-- Passing to a shifted family preserving every face number gives
exactly the same normalized power series. -/
theorem shiftedNormalized_eq_forestH {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (D : Finset V) (P : Finset (Finset ℕ)) (m : ℕ)
    (hP : ∀ i, (shiftedRank P i).card=(Exterior.degreeFaces G D i).card) :
    shiftedNormalized P m = forestH G D m := by
  classical
  let N := max D.card (P.sup Finset.card)+1
  have H (A : Finset ℕ) (hA : A ∈ P) : A.card<N := by
    have H := Finset.le_sup (f:=Finset.card) hA
    dsimp [N]
    omega
  rw [shiftedNormalized,forestH,scaleAt_nat,shiftedFaceSum_degreeSum P ratio N H,
    Exterior.independenceSeries_degreeSum G D ratio N (by dsimp [N]; omega)]
  simp only [hP]

/-- Head deletion, through the extension rank, preserves the reduced-quota count. -/
theorem quotaWeight_shiftedTail {P : Finset (Finset ℕ)} {m k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : k+q ≤ m) (hkb : k+b+q=m) :
    ((shiftedRank (shiftedTail P q) k).card : ℚ) = quotaWeight (shiftedNormalized P m) k b := by
  have H := shiftedPattern_count_quotaWeight (P:=P) (k:=k) (b:=b+q)
    hdown hshift (by rwa [show k+(b+q)=m by omega]) (q:=q) (S:=∅) (Finset.empty_subset _)
    (by simp) (by simp)
  have he : (shiftedPattern P q k ∅).card = (shiftedRank (shiftedTail P q) k).card := by
    simpa using shiftedPattern_card (P:=P) (m:=m) hdown hshift hext (S:=∅)
      (by simp : (∅ : Finset ℕ) ⊆ Finset.range q) (by simp : (∅ : Finset ℕ).card ≤ k)
      (by simpa [Nat.add_comm] using hm : q+(k-(∅ : Finset ℕ).card)≤m)
  simpa [he,show k+(b+q)=m by omega] using H

#print axioms shiftedNormalized_eq_forestH
#print axioms quotaWeight_shiftedTail

end HTTrees
