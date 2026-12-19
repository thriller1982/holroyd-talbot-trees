module

public import HTTrees.TreeJ7LaurentDeletion
public import HTTrees.TreeJ7BoxFromCuts

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries BigOperators

noncomputable def j7XCap {n : ℕ} (A B : ExteriorAmbient n) (r : ℕ) (P : ℚ) : Fin 4→ℚ→ℚ :=
  ![fun s=>A.atomicCutMass (r-3) r s/P,fun s=>A.atomicCutMass (r-2) (r-1) s/P,
    fun s=>B.atomicCutMass (r-2) (r-1) s/P,fun s=>B.atomicCutMass (r-1) (r-2) s/P]

noncomputable def j7WCap {n : ℕ} (A B : ExteriorAmbient n) (r : ℕ) (P : ℚ) : Fin 4→ℚ→ℚ :=
  ![fun s=>B.atomicCutMass r (r-3) s/P,fun s=>B.atomicCutMass (r-1) (r-2) s/P,
    fun s=>A.atomicCutMass (r-1) (r-2) s/P,fun s=>A.atomicCutMass (r-2) (r-1) s/P]

noncomputable def j7NCap {n : ℕ} (C : ExteriorAmbient n) (r : ℕ) (P : ℚ) : ℚ→ℚ :=
  fun s=>C.atomicCutMass (r-2) (r-1) s/P

theorem j7_capacities_mono {n r : ℕ} (hr : 62≤r) (hn : 2*r-3≤n) (A B C : ExteriorAmbient n)
    (hA : A.HasDepth (2*r-3)) (hB : B.HasDepth (2*r-3)) (hC : C.HasDepth (2*r-3))
    {P : ℚ} (hP : 0≤P) :
    (∀ j, Monotone (j7XCap A B r P j)) ∧ (∀ j, Monotone (j7WCap A B r P j)) ∧ Monotone (j7NCap C r P) := by
  have H (D : ExteriorAmbient n) (hD : D.HasDepth (2*r-3)) (p q : ℕ) (E : p+q=2*r-3) :
      Monotone (fun s => D.atomicCutMass p q s/P) :=
    fun s t h=>div_le_div_of_nonneg_right (D.atomicCutMass_mono (E.symm ▸ hn) (E.symm ▸ hD) h) hP
  refine ⟨?_,?_,H C hC _ _ (by omega)⟩
  · intro j
    fin_cases j
    · exact H A hA _ _ (by omega)
    · exact H A hA _ _ (by omega)
    · exact H B hB _ _ (by omega)
    · exact H B hB _ _ (by omega)
  · intro j
    fin_cases j
    · exact H B hB _ _ (by omega)
    · exact H B hB _ _ (by omega)
    · exact H A hA _ _ (by omega)
    · exact H A hA _ _ (by omega)

/-- Exact dyadic capacities (upper envelope only for the full inverse
weight), written in the archive's weight conventions. -/
theorem j7_capacities_brackets {n r : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {v : Fin n} (hv : v∈D) (hr : 62≤r) (A B C : ExteriorAmbient n) (Q : ℤ⟦X⟧)
    (hA : A.normalization (2*r-3)=forestH G (outsideClosed G D v) (2*r-1:ℤ)-dimensionNormalize (2*r-1) Q)
    (hB : B.normalization (2*r-3)=forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q))
    (hC : C.normalization (2*r-3)=forestH G D (2*r-1:ℤ))
    (hP : 0≤momentL G D r X) (hLaurent : momentL G D r 1≤5*momentL G D r X)
    {i : ℕ} (hi : i≤4096) :
    let P := momentL G D r X
    let b := j7BracketMass G D v r (dimensionNormalize (2*r-1) Q)
    (∀ j, j7XCap A B r P j ((i:ℚ)/4096)≤b (j7XWeight j) i) ∧
    (∀ j, j7WCap A B r P j ((i:ℚ)/4096)≤b (j7WWeight j) i) ∧
    j7NCap C r P ((i:ℚ)/4096)≤b wtT i := by
  let R := dimensionNormalize (2*r-1) Q
  let P := momentL G D r X
  let L := initialGridPoly 12 i
  let s := (i:ℚ)/4096
  let q : ℚ⟦X⟧ := 1-X
  let b := j7BracketMass G D v r R
  let m := j7Measure G D v r R
  have AO (p u : ℕ) (hpu : p+u=2*r-3) :
      A.atomicCutMass p u s = atomicQuotaMass
        (forestH G (outsideClosed G D v) (2*r-1:ℤ)-R) p u s := by
    rw [ExteriorAmbient.atomicCutMass,hpu,hA]
  have BO (p u : ℕ) (hpu : p+u=2*r-3) :
      B.atomicCutMass p u s = atomicQuotaMass
        (forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)) p u s := by
    rw [ExteriorAmbient.atomicCutMass,hpu,hB]
  obtain ⟨b0,b1,b2,b3,c0,c1,c2,bN⟩ := j7_regular_masses G D v r R hi
  change b j7f₀ i=m 1 (X^2*L)/P at b0
  change b j7f₁ i=m 1 (X*q*L)/P at b1
  change b j7f₂ i=(m 0 (X*L)+m 1 (X*q*L))/P at b2
  change b j7f₃ i=(m 0 (q*L)+m 1 (q^2*L))/P at b3
  change b (crossWeight j7f₀) i=m 1 (X*q*L)/P at c0
  change b (crossWeight j7f₁) i=m 1 (q^2*L)/P at c1
  change b (crossWeight j7f₂) i=(m 0 (q*L)+m 1 (q^2*L))/P at c2
  change b wtT i=(m 0 (X*L)+m 1 (X*L))/P at bN
  have pow4096 : (2:ℚ)^12=4096 := by norm_num
  have qXL : (1-X)*(X*initialGridPoly 12 i)=X*q*L := by dsimp [q,L]; ring
  have J0 : A.atomicCutMass (r-3) r s=m 1 (X^2*L) := by
    rw [AO _ _ (by omega)]
    have C := j7_link_capacity G D v hr (p:=r-3) (q:=r) (a:=2) (b:=0) (d:=12) (i:=i)
      (by decide) hi (by omega) (by omega) (by decide) R
    simpa only [s,pow4096,pow_zero,mul_one] using C
  have J1 : A.atomicCutMass (r-2) (r-1) s=m 1 (X*q*L) := by
    rw [AO _ _ (by omega)]
    have C := j7_link_capacity G D v hr (p:=r-2) (q:=r-1) (a:=1) (b:=1) (d:=12) (i:=i)
      (by decide) hi (by omega) (by omega) (by decide) R
    simpa only [s,pow4096,pow_one] using C
  have J2 : A.atomicCutMass (r-1) (r-2) s=m 1 (q^2*L) := by
    rw [AO _ _ (by omega)]
    have C := j7_link_capacity G D v hr (p:=r-1) (q:=r-2) (a:=0) (b:=2) (d:=12) (i:=i)
      (by decide) hi (by omega) (by omega) (by decide) R
    simpa only [s,pow4096,pow_zero,one_mul] using C
  have H1 : B.atomicCutMass (r-2) (r-1) s=m 0 (X*L)+m 1 (X*q*L) := by
    rw [BO _ _ (by omega)]
    have C := j7_delete_capacity G D v hr (p:=r-2) (q:=r-1) (a:=1) (b:=0) (d:=12) (i:=i)
      (by decide) hi (by omega) (by omega) (by decide) Q
    simpa only [s,pow4096,pow_zero,pow_one,mul_one,qXL] using C
  have H2 : B.atomicCutMass (r-1) (r-2) s=m 0 (q*L)+m 1 (q^2*L) := by
    rw [BO _ _ (by omega)]
    have C := j7_delete_capacity G D v hr (p:=r-1) (q:=r-2) (a:=0) (b:=1) (d:=12) (i:=i)
      (by decide) hi (by omega) (by omega) (by decide) Q
    simpa only [s,pow4096,pow_zero,one_mul,pow_one,pow_two,mul_assoc] using C
  have H0 : B.atomicCutMass r (r-3) s/P≤b (crossWeight j7f₃) i := by
    rw [BO _ _ (by omega)]
    exact j7_full_delete_bracket_upper hv hr hi Q hP hLaurent
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j
    · change A.atomicCutMass (r-3) r s/P≤b j7f₀ i
      rw [J0,b0]
    · change A.atomicCutMass (r-2) (r-1) s/P≤b j7f₁ i
      rw [J1,b1]
    · change B.atomicCutMass (r-2) (r-1) s/P≤b j7f₂ i
      rw [H1,b2]
    · change B.atomicCutMass (r-1) (r-2) s/P≤b j7f₃ i
      rw [H2,b3]
  · intro j
    fin_cases j
    · exact H0
    · change B.atomicCutMass (r-1) (r-2) s/P≤b (crossWeight j7f₂) i
      rw [H2,c2]
    · change A.atomicCutMass (r-1) (r-2) s/P≤b (crossWeight j7f₁) i
      rw [J2,c1]
    · change A.atomicCutMass (r-2) (r-1) s/P≤b (crossWeight j7f₀) i
      rw [J1,c0]
  · change C.atomicCutMass (r-2) (r-1) s/P≤b wtT i
    rw [ExteriorAmbient.atomicCutMass,show r-2+(r-1)=2*r-3 by omega,hC]
    have K := j7_new_image_capacity G D hr (d:=12) (i:=i) (by decide) hi
    change atomicQuotaMass (forestH G D (2*r-1:ℤ)) (r-2) (r-1) s=momentL G D r (X^2*L) at K
    have U := j7_measure_total (G:=G) hv (by omega : 0<r) R (X*L)
    rw [Fin.sum_univ_two,← mul_assoc,← pow_two] at U
    rw [K,bN,U]

#print axioms j7_capacities_brackets

end HTTrees.Exterior
