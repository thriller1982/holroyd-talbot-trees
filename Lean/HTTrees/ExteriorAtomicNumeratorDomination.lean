module

public import HTTrees.AtomicFailureDomination
public import HTTrees.ExteriorAtomicHomologyCorrection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem numeratorAtomicMass_reserve_failure_le (P : ℚ⟦X⟧) (k b c : ℕ)
    (h : ∀ i≤k, 0≤coeff i (numeratorNormalize (k+b+c) P))
    {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    numeratorAtomicMass P k b s≤numeratorAtomicMass P k (b+c) s := by
  have E : numeratorNormalize (k+b+c) P=(1-X)^c*numeratorNormalize (k+b) P := by
    unfold numeratorNormalize
    rw [pow_add]
    ring
  have K : ∀ i≤k,0≤coeff i ((1-X)^c*numeratorNormalize (k+b) P) := E ▸ h
  have H := atomic_reserve_failures_domination_prefix k b c (numeratorNormalize (k+b) P) K hs0 hs1
  unfold numeratorAtomicMass
  rw [← Nat.add_assoc,E]
  exact H

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

theorem transition_D_atomic_mass_le {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L)
    (k : ℕ) {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1)
    (hB : ∀ i≤k+1, 0≤coeff i (numeratorNormalize (2*k+2)
      (geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum)))
    (hE : ∀ i≤k+1, 0≤coeff i (numeratorNormalize (2*k+2) (geom (-1)*ratSeries (homologySeries G J a))))
    (hP : ∀ i≤k+1, 0≤coeff i (numeratorNormalize (2*k+3)
      (geom (-1)*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a))))) :
    let q := geom (-1)
    let ZJ := independenceSeries G J (X : ℚ⟦X⟧)
    let ZB := ((branchDeletingDomains G H l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
    let hJ₀ := ratSeries (homologySeries G J a)
    let hH₀ := ratSeries (homologySeries G H a)
    numeratorAtomicMass (ratSeries (cycleSeries G H a)) (k+2) k s ≤
      numeratorAtomicMass (q*ZJ) (k+2) k s +
      numeratorAtomicMass (q*ZB) (k+1) (k+1) s +
      numeratorAtomicMass (q*hJ₀) (k+1) (k+1) s +
      numeratorAtomicMass (q*(hH₀-hJ₀)) (k+1) (k+2) s := by
  dsimp only
  have HF := transition_T4_numerators (G:=G) l hl hH hJ a
  dsimp only at HF
  have E := HF.2.2.2.2
  have HZ := independenceSeries_branch_split G H l hl hH
  rw [hJ] at HZ
  have castList (S : List (Finset V)) :
      ratSeries ((S.map (fun E => independenceSeries G E (X : ℤ⟦X⟧))).sum) =
        (S.map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum := by
    induction S with
    | nil => simp
    | cons E S ih => simp only [List.map_cons,List.sum_cons,map_add,ratSeries_independence,ih]
  have HZ' := congrArg ratSeries HZ
  simp only [map_add,map_mul,ratSeries_independence,castList] at HZ'
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  rw [HX] at HZ'
  rw [HZ'] at E
  let q := geom (-1)
  let ZB := ((branchDeletingDomains G H l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
  rw [← E]
  have E' : q*(independenceSeries G J X + X*ZB) =
      q*independenceSeries G J X + X*(q*ZB) := by ring
  change numeratorAtomicMass (q*(independenceSeries G J X+X*ZB)+_+_) _ _ _ ≤ _
  rw [E']
  have G₀ (P : ℚ⟦X⟧) : numeratorAtomicMass (X*q*P) (k+2) k s =
      numeratorAtomicMass (q*P) (k+1) k s := by
    rw [mul_assoc]
    exact numeratorAtomicMass_X_mul _ (k+1) k s
  rw [numeratorAtomicMass_add,numeratorAtomicMass_add,numeratorAtomicMass_add,
    numeratorAtomicMass_X_mul,G₀,G₀]
  have RB := numeratorAtomicMass_reserve_failure_le (q*ZB) (k+1) k 1
    (by simpa only [show k+1+k+1=2*k+2 by omega] using hB) hs0 hs1
  have RE := numeratorAtomicMass_reserve_failure_le (q*ratSeries (homologySeries G J a)) (k+1) k 1
    (by simpa only [show k+1+k+1=2*k+2 by omega] using hE) hs0 hs1
  have RP := numeratorAtomicMass_reserve_failure_le
    (q*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a))) (k+1) k 2
    (by simpa only [show k+1+k+2=2*k+3 by omega] using hP) hs0 hs1
  exact add_le_add (add_le_add (add_le_add le_rfl RB) RE) RP

#print axioms transition_D_atomic_mass_le

end HTTrees.Exterior
