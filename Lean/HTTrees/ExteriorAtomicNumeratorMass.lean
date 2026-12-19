module

public import HTTrees.ExteriorT4Numerators
public import HTTrees.QuotaAtomicContinuation

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

/-- Apply normalization to a numerator with the common independence
polynomial already cleared. -/
noncomputable def numeratorNormalize (d : ℕ) (Q : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (1-X)^d * ratioSubstQ Q

noncomputable def numeratorAtomicMass (Q : ℚ⟦X⟧) (r b : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (numeratorNormalize (r+b) Q) r b s

theorem numeratorNormalize_add (m : ℕ) (P Q : ℚ⟦X⟧) :
    numeratorNormalize m (P+Q)=numeratorNormalize m P+numeratorNormalize m Q := by
  simp only [numeratorNormalize,map_add,mul_add]

theorem numeratorNormalize_sub (m : ℕ) (P Q : ℚ⟦X⟧) :
    numeratorNormalize m (P-Q)=numeratorNormalize m P-numeratorNormalize m Q := by
  simp only [numeratorNormalize,map_sub,mul_sub]

theorem numeratorNormalize_add_depth (m c : ℕ) (P : ℚ⟦X⟧) :
    numeratorNormalize (m+c) P=(1-X)^c*numeratorNormalize m P := by
  simp only [numeratorNormalize,pow_add]
  ring

theorem numeratorNormalize_X_mul (m : ℕ) (P : ℚ⟦X⟧) :
    numeratorNormalize (m+1) (X*P)=X*numeratorNormalize m P := by
  let S := ratioSubstQ P
  have E : ratioSubstQ (X : ℚ⟦X⟧)=ratio := PowerSeries.substAlgHom_X _
  simp only [numeratorNormalize,map_mul,E,pow_succ]
  change ((1-X)^m*(1-X))*(ratio*S)=X*((1-X)^m*S)
  calc
    _ = (1-X)^m*((1-X)*ratio)*S := by ring
    _ = _ := by rw [q_mul_ratio]; ring

theorem numeratorAtomicMass_add (P Q : ℚ⟦X⟧) (r b : ℕ) (s : ℚ) :
    numeratorAtomicMass (P+Q) r b s=numeratorAtomicMass P r b s+numeratorAtomicMass Q r b s := by
  simp only [numeratorAtomicMass,numeratorNormalize_add,atomicQuotaMass_add]

theorem numeratorAtomicMass_sub (P Q : ℚ⟦X⟧) (r b : ℕ) (s : ℚ) :
    numeratorAtomicMass (P-Q) r b s=numeratorAtomicMass P r b s-numeratorAtomicMass Q r b s := by
  simp only [numeratorAtomicMass,numeratorNormalize_sub,atomicQuotaMass_sub]

theorem numeratorAtomicMass_X_mul (P : ℚ⟦X⟧) (r b : ℕ) (s : ℚ) :
    numeratorAtomicMass (X*P) (r+1) b s=numeratorAtomicMass P r b s := by
  rw [numeratorAtomicMass,show r+1+b=r+b+1 by omega,numeratorNormalize_X_mul,atomicQuotaMass_X_mul]
  rfl

theorem numeratorAtomicMass_X_pow_mul (P : ℚ⟦X⟧) (r b j : ℕ) (s : ℚ) :
    numeratorAtomicMass (X^j*P) (r+j) b s=numeratorAtomicMass P r b s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,show r+(j+1)=r+j+1 by omega,numeratorAtomicMass_X_mul,ih]

theorem numeratorAtomicMass_reserve_failure {p r b : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut p b s) (hr : r≤p) (P : ℚ⟦X⟧) (c : ℕ) :
    numeratorAtomicMass P r (b+c) s=numeratorAtomicMass P r b s := by
  rw [numeratorAtomicMass,← Nat.add_assoc,numeratorNormalize_add_depth,
    hs.atomic_reserve_failures hr (numeratorNormalize (r+b) P) c]
  rfl

theorem numeratorAtomicMass_reserve_failure_third (P : ℚ⟦X⟧) (r b c : ℕ) (h : r≤b+1) :
    numeratorAtomicMass P r (b+c) (1/3)=numeratorAtomicMass P r b (1/3) := by
  rw [numeratorAtomicMass,← Nat.add_assoc,numeratorNormalize_add_depth]
  exact (atomic_reserve_failures_alternating r (numeratorNormalize (r+b) P) c).1 b h

theorem numeratorAtomicMass_reserve_failure_twoThirds (P : ℚ⟦X⟧) (r b c : ℕ) (h : r≤b) :
    numeratorAtomicMass P r (b+c) (2/3)=numeratorAtomicMass P r b (2/3) := by
  rw [numeratorAtomicMass,← Nat.add_assoc,numeratorNormalize_add_depth]
  exact (atomic_reserve_failures_alternating r (numeratorNormalize (r+b) P) c).2 b h

theorem transition_tE_reserve (P : ℚ⟦X⟧) (k : ℕ) {s : ℚ}
    (hs : QuotaAdmissibleCut (k+1) (k+1) s ∨ s=1/3 ∨ s=2/3) :
    numeratorAtomicMass P k (k+2) s=numeratorAtomicMass P k (k+1) s := by
  rcases hs with h|rfl|rfl
  · exact numeratorAtomicMass_reserve_failure h (by omega) P 1
  · exact numeratorAtomicMass_reserve_failure_third P k (k+1) 1 (by omega)
  · exact numeratorAtomicMass_reserve_failure_twoThirds P k (k+1) 1 (by omega)

theorem numeratorNormalize_ratSeries (m : ℕ) (P : ℤ⟦X⟧) :
    numeratorNormalize m (ratSeries P)=dimensionNormalize m P := rfl

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

/-- At admissible transition cuts, the deletion kernel mass splits exactly
into its link, its rank-shifted branches (with one extra failure), and
the two homology corrections with their respective failure quotas. -/
theorem transition_D_atomic_mass {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L)
    (k : ℕ) {s : ℚ} (hs : QuotaAdmissibleCut (k+2) k s ∨ s=1/3) :
    let q := geom (-1)
    let ZJ := independenceSeries G J (X : ℚ⟦X⟧)
    let ZB := ((branchDeletingDomains G H l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
    let hJ₀ := ratSeries (homologySeries G J a)
    let hH₀ := ratSeries (homologySeries G H a)
    numeratorAtomicMass (ratSeries (cycleSeries G H a)) (k+2) k s =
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
  change numeratorAtomicMass (q*(independenceSeries G J X+X*ZB)+_+_) _ _ _ = _
  rw [E']
  have G₀ (P : ℚ⟦X⟧) : numeratorAtomicMass (X*q*P) (k+2) k s =
      numeratorAtomicMass (q*P) (k+1) k s := by
    rw [mul_assoc]
    exact numeratorAtomicMass_X_mul _ (k+1) k s
  have R (P : ℚ⟦X⟧) (c : ℕ) :
      numeratorAtomicMass P (k+1) (k+c) s=numeratorAtomicMass P (k+1) k s := by
    rcases hs with h|rfl
    · exact numeratorAtomicMass_reserve_failure h (by omega) P c
    · exact numeratorAtomicMass_reserve_failure_third P (k+1) k c le_rfl
  rw [numeratorAtomicMass_add,numeratorAtomicMass_add,numeratorAtomicMass_add,
    numeratorAtomicMass_X_mul,G₀,G₀,
    R (q*ZB) 1,R (q*ratSeries (homologySeries G J a)) 1,
    R (q*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a))) 2]

/-- The first three corrected numerators translate to the actual cut masses
with no restriction on the cut. In the independent-support branch case,
the branch sum is the corrected C numerator. -/
theorem transition_AB_C_atomic_mass {G : SimpleGraph V} {H J C : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J)
    (hL : ∀ u∈l,u∉C) (hCI : Independent G C)
    (a : V → L) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0)
    (k : ℕ) (s : ℚ) :
    let q := geom (-1)
    let ZJ := independenceSeries G J (X : ℚ⟦X⟧)
    let ZB := ((branchDeletingDomains G H l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
    let hJ₀ := ratSeries (homologySeries G J a)
    let hH₀ := ratSeries (homologySeries G H a)
    (numeratorAtomicMass (ratSeries (imageSeries G J a)) k (k+2) s =
      numeratorAtomicMass (q*ZJ) k (k+2) s-numeratorAtomicMass (q*hJ₀) k (k+2) s) ∧
    (numeratorAtomicMass (ratSeries (cycleSeries G J a)) (k+1) (k+1) s =
      numeratorAtomicMass (q*ZJ) (k+1) (k+1) s+numeratorAtomicMass (q*hJ₀) k (k+1) s) ∧
    (numeratorAtomicMass (ratSeries (imageSeries G J a)) (k+1) (k+1) s =
      numeratorAtomicMass (q*ZJ) (k+1) (k+1) s-numeratorAtomicMass (q*hJ₀) (k+1) (k+1) s) ∧
    (numeratorAtomicMass (ratSeries ((branchDeletingDomains G H l).map
      (fun E => imageSeries G E a)).sum) k (k+2) s =
      numeratorAtomicMass (q*ZB) k (k+2) s -
        numeratorAtomicMass (q*(hH₀-hJ₀)) (k+1) (k+2) s) := by
  dsimp only
  constructor
  · rw [ratSeries_exterior_image_defect,mul_sub,numeratorAtomicMass_sub]
  constructor
  · rw [ratSeries_exterior_cycle_defect,mul_add,mul_left_comm _ X,numeratorAtomicMass_add,
      numeratorAtomicMass_X_mul]
  constructor
  · rw [ratSeries_exterior_image_defect,mul_sub,numeratorAtomicMass_sub]
  · have HF := transition_T4_numerators (G:=G) l hl hH hJ a
    dsimp only at HF
    have H₄ := HF.2.2.2.1
    have E := independent_support_imageSeries_branch_split G H C l hl hH hL hCI a ha hn
    rw [hJ] at E
    have E' := congrArg ratSeries E
    have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
    simp only [map_add,map_mul,HX] at E'
    rw [E',add_sub_cancel_left] at H₄
    let Q := geom (-1) * ((branchDeletingDomains G H l).map
      (fun E => independenceSeries G E X)).sum
    let P := geom (-1)*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a))
    let S := ratSeries ((branchDeletingDomains G H l).map (fun E => imageSeries G E a)).sum
    have Hraw : X^2*Q-X*P=X^2*S := by
      calc
        _ = X^2*geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum -
            X*geom (-1)*(ratSeries (homologySeries G H a)-ratSeries (homologySeries G J a)) := by
          dsimp only [Q,P]
          ring
        _ = _ := by rw [H₄]; dsimp only [S]; ring
    have Hm := congrArg (fun P => numeratorAtomicMass P (k+2) (k+2) s) Hraw
    change numeratorAtomicMass (X^2*Q-X*P) (k+2) (k+2) s =
      numeratorAtomicMass (X^2*S) (k+2) (k+2) s at Hm
    rw [numeratorAtomicMass_sub,numeratorAtomicMass_X_pow_mul Q k (k+2) 2,
      show k+2=k+1+1 by omega,numeratorAtomicMass_X_mul P (k+1),
      ← show k+2=k+1+1 by omega,numeratorAtomicMass_X_pow_mul S k (k+2) 2] at Hm
    exact Hm.symm

#print axioms transition_D_atomic_mass
#print axioms transition_AB_C_atomic_mass

end HTTrees.Exterior
