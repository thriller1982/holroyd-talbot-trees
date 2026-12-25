module

public import HTTrees.Section8LaurentBridge
public import HTTrees.TreeJ8ForestMixture

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

theorem phi_component_sum_quota (K B h : ℕ) (H : ℚ⟦X⟧) :
    phi K (K+B) (X^h*H) =
      ∑ i : Fin (K+1), coeff i.val H * chooseMoment (K-i.val+B) (K-i.val) h := by
  rw [show X^h*H=H*X^h from mul_comm _ _,phi_mixture (by omega),Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have I := Finset.mem_range.mp hi
  rw [dite_eq_left I,show K+B-i=K-i+B by omega,phi_monomial (by omega)]
  rfl

theorem phi_component_sum_quota_zero (K B : ℕ) (H : ℚ⟦X⟧) :
    ∑ i : Fin (K+1), coeff i.val H * chooseMoment (K-i.val+B) (K-i.val) 0 =
      phi K (K+B) H := by
  simpa only [pow_zero,one_mul] using (phi_component_sum_quota K B 0 H).symm

end HTTrees.ForestAnalytic

namespace HTTrees.Section8

open ForestAnalytic PowerSeries
open scoped BigOperators PowerSeries

/-- Two (or more) normalized positive series use a common success quota
but each group may have its own failure quota. -/
theorem atom_mixture_of_quota_groups {J : Type*} [Fintype J] [DecidableEq J]
    (H : J→ℚ⟦X⟧) (B : J→ℕ) {r K : ℕ} (hr : 62≤r)
    (hK : ∀ j, K≤B j) (hB : ∀ j, r-1≤B j) (hH : ∀ j, CoeffNN (H j))
    {P : ℚ} (hP : 0<P) (hNorm : (∑ j, phi K (K+B j) (H j))=P) :
    ∃ m : J × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=phi K (K+B j) (X^h.val*H j)/P) ∧
      (∑ a : J × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1) := by
  let I := J × Fin (K+1)
  let k₀ : I→ℕ := fun p => K-p.2.val
  let b₀ : I→ℕ := fun p => B p.1
  let q : I→ℚ := fun p => chooseMoment (k₀ p+b₀ p) (k₀ p) 0
  let c : I→ℚ := fun p => coeff p.2.val (H p.1)*q p/P
  have Q (p : I) : 0<q p := by
    dsimp [q]
    rw [chooseMoment_zero]
    exact_mod_cast Nat.choose_pos (show k₀ p≤k₀ p+b₀ p by omega)
  have hc₀ (p : I) : 0≤c p :=
    div_nonneg (mul_nonneg (hH p.1 p.2.val) (Q p).le) hP.le
  have hc₁ : ∑ p,c p=1 := by
    rw [Fintype.sum_prod_type]
    have E (j : J) : (∑ i : Fin (K+1), c (j,i)) = phi K (K+B j) (H j)/P := by
      change ∑ i : Fin (K+1),
        (coeff i.val (H j)*chooseMoment (K-i.val+B j) (K-i.val) 0)/P = _
      simp only [div_eq_mul_inv,← Finset.sum_mul,phi_component_sum_quota_zero]
    simp only [E,div_eq_mul_inv,← Finset.sum_mul,hNorm,mul_inv_cancel₀ hP.ne']
  have HK (p : I) : k₀ p≤b₀ p := (Nat.sub_le ..).trans (hK p.1)
  obtain ⟨m,hm₀,hm₁,E⟩ :=
    atom_convex_hull_of_grouped_components (fun p : I => p.1) k₀ b₀ r hr HK (fun p => hB p.1)
      c hc₀ hc₁
  refine ⟨m,hm₀,hm₁,?_,?_⟩
  · intro j h hh
    rw [(E j).1 h hh,Fintype.sum_prod_type]
    have Z (g : J) : (∑ y : Fin (K+1), if (g,y).1=j then c (g,y) *
        (chooseMoment (k₀ (g,y)+b₀ (g,y)) (k₀ (g,y)) h.val /
          chooseMoment (k₀ (g,y)+b₀ (g,y)) (k₀ (g,y)) 0) else 0) =
        if g=j then phi K (K+B j) (X^h.val*H j)/P else 0 := by
      by_cases W : g=j
      · subst g
        simp only [ite_true,phi_component_sum_quota,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hqi := (Q (j,i)).ne'
        change ((coeff i.val (H j)*q (j,i))*P⁻¹)*
          (chooseMoment (K-i.val+B j) (K-i.val) h.val*(q (j,i))⁻¹) =
          coeff i.val (H j)*chooseMoment (K-i.val+B j) (K-i.val) h.val*P⁻¹
        field_simp [hqi,hP.ne']
      · simp [W]
    simp only [Z,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · rw [Fintype.sum_prod_type]
    simp only [(E _).2]
    rw [Finset.sum_comm]
    have U (p : I) : (1/((k₀ p+b₀ p:ℕ):ℚ))*(1+(k₀ p:ℚ)/((k₀ p+b₀ p:ℕ):ℚ))≤1/((r:ℚ)-1) :=
      (Exterior.j8_component_parameter (HK p) (hB p.1) hr).2.2.2.2
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    calc
      _ ≤ ∑ p, c p*(1/((r:ℚ)-1)) := Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (U p) (hc₀ p))
      _ = _ := by rw [← Finset.sum_mul,hc₁,one_mul]

#print axioms atom_mixture_of_quota_groups

end HTTrees.Section8
