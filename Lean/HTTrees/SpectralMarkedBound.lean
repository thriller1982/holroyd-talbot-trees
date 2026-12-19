module

public import HTTrees.SpectralSupportSeries

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type} [LinearOrder V]

theorem derivative_marked_monomial (d : ℕ) :
    derivative ((X:ℚ⟦X⟧)^d)=C (d:ℚ)*X^(d-1) := by
  rw [Derivation.leibniz_pow,derivative_X,smul_eq_mul,mul_one,nsmul_eq_mul]
  simp

/-- Move a marked element from the selected set to its unused
complement. The associated residual series can only increase. -/
theorem marked_upper_bound (G : SimpleGraph V) (Y : Finset V) (P : Finset V→ℚ⟦X⟧)
    (hP : ∀ D∈independentFaces G Y,CoeffNN (P D))
    (hMono : ∀ D∈independentFaces G Y, ∀ x∈D,CoeffNN (P (D.erase x)-P D)) :
    let S := independentFaces G Y
    CoeffNN (C (Y.card:ℚ)*markedSeries S Finset.card P-
      (1+X)*markedUpper S Finset.card P) := by
  intro S
  let L : Finset ((Σ _ : Finset V,V)) := S.sigma id
  let R : Finset ((Σ _ : Finset V,V)) := S.sigma (fun D=>Y\D)
  let f (z : Σ _ : Finset V,V) : Σ _ : Finset V,V := ⟨z.1.erase z.2,z.2⟩
  let l (z : Σ _ : Finset V,V) : ℚ⟦X⟧ := X^(z.1.card-1)*P z.1
  let r (z : Σ _ : Finset V,V) : ℚ⟦X⟧ := X^(z.1.card)*P z.1
  have maps (z : Σ _ : Finset V,V) (hz : z∈L) : f z∈R := by
    obtain ⟨D,x⟩ := z
    obtain ⟨hD,hx⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hDY,hDI⟩ := mem_independentFaces.mp hD
    exact Finset.mem_sigma.mpr ⟨mem_independentFaces.mpr
      ⟨(Finset.erase_subset _ _).trans hDY,hDI.mono (Finset.erase_subset _ _)⟩,
      Finset.mem_sdiff.mpr ⟨hDY hx,Finset.notMem_erase _ _⟩⟩
  have inj : Set.InjOn f (↑L : Set (Σ _ : Finset V,V)) := by
    rintro ⟨D,x⟩ hx ⟨E,y⟩ hy he
    have e : x=y := congrArg (fun z : Σ _ : Finset V,V=>z.2) he
    subst y
    have e' : D.erase x=E.erase x := congrArg Sigma.fst he
    have C := congrArg (insert x) e'
    have HX : x∈D := (Finset.mem_sigma.mp hx).2
    have HY : x∈E := (Finset.mem_sigma.mp hy).2
    rw [Finset.insert_erase HX,Finset.insert_erase HY] at C
    subst E
    rfl
  have point (z : Σ _ : Finset V,V) (hz : z∈L) : CoeffNN (r (f z)-l z) := by
    obtain ⟨D,x⟩ := z
    obtain ⟨hD,hx⟩ := Finset.mem_sigma.mp hz
    change CoeffNN (X^((D.erase x).card)*P (D.erase x)-X^(D.card-1)*P D)
    have HX : x∈D := hx
    rw [Finset.card_erase_of_mem HX,← mul_sub]
    exact (coeffNN_X.pow _).mul (hMono _ hD _ HX)
  have Le (j : ℕ) : coeff j (∑ z∈L,l z) ≤ coeff j (∑ z∈R,r z) := by
    simp only [map_sum]
    calc
      _  ≤  ∑ z∈L,coeff j (r (f z)) := Finset.sum_le_sum (fun z hz=>sub_nonneg.mp (by
        simpa only [map_sub] using point z hz j))
      _ = ∑ z∈L.image f,coeff j (r z) := (Finset.sum_image (f:=fun z=>coeff j (r z)) inj).symm
      _  ≤  _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr maps)
        (fun z hz _=> ((coeffNN_X.pow _).mul (hP _ (Finset.mem_sigma.mp hz).1)) j)
  have lsum : (∑ z∈L,l z)=markedUpper S Finset.card P := by
    simp only [L,Finset.sum_sigma,markedUpper]
    apply Finset.sum_congr rfl
    intro D hD
    change (∑ x∈D,X^(D.card-1)*P D)=derivative (X^D.card)*P D
    rw [derivative_marked_monomial,Finset.sum_const,nsmul_eq_mul]
    simp [mul_assoc]
  have rsum : (∑ z∈R,r z)=C (Y.card:ℚ)*markedSeries S Finset.card P-X*markedUpper S Finset.card P := by
    simp only [R,Finset.sum_sigma,markedSeries,markedUpper,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D hD
    have hDY := (mem_independentFaces.mp hD).1
    change (∑ x∈Y\D,X^D.card*P D)=C (Y.card:ℚ)*(X^D.card*P D)-
      X*(derivative (X^D.card)*P D)
    rw [Finset.sum_const,nsmul_eq_mul,derivative_marked_monomial]
    by_cases h : D.card=0
    · simp [h,Finset.card_sdiff_of_subset hDY]
    · have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero h
      rw [show X*(C (D.card:ℚ)*X^(D.card-1)*P D)=C (D.card:ℚ)*X^D.card*P D by
        rw [show (X:ℚ⟦X⟧)*(C (D.card:ℚ)*X^(D.card-1)*P D)=
          C (D.card:ℚ)*(X^(D.card-1)*X)*P D by ring,←pow_succ,Nat.sub_add_cancel hD1]]
      rw [Finset.card_sdiff_of_subset hDY,Nat.cast_sub (Finset.card_le_card hDY)]
      have E (n : ℕ) : (↑n:ℚ⟦X⟧)=C (n:ℚ) := by simp
      simp only [E]
      ring
  intro j
  have E := Le j
  rw [lsum,rsum] at E
  rw [add_mul,one_mul,map_sub,map_add]
  rw [map_sub] at E
  linarith only [E]

#print axioms marked_upper_bound
end HTTrees.Exterior
