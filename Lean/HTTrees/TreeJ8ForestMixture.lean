module

public import HTTrees.Section8AtomRows
public import HTTrees.TreeSecondBandDyadic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

theorem phi_monomial_component_sum (r h : ℕ) (H : ℚ⟦X⟧) :
    phi r (2*r) (X^h*H) =
      ∑ i : Fin (r+1), coeff i.val H * chooseMoment (2*r-i.val) (r-i.val) h := by
  rw [show X^h*H=H*X^h from mul_comm _ _,phi_mixture (by omega),Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi),phi_monomial (by omega)]
  rfl

theorem phi_component_normalization (r : ℕ) (H : ℚ⟦X⟧) :
    (∑ i : Fin (r+1), coeff i.val H * chooseMoment (2*r-i.val) (r-i.val) 0) = phi r (2*r) H := by
  simpa only [pow_zero,one_mul] using (phi_monomial_component_sum r 0 H).symm

end HTTrees.ForestAnalytic

namespace HTTrees.Section8

open ForestAnalytic PowerSeries
open scoped BigOperators PowerSeries

/-- Finite binomial mixtures for an arbitrary nonnegative series. -/
theorem phi_atom_mixture (H : ℚ⟦X⟧) {r : ℕ} (hr : 62≤r)
    (HC : CoeffNN H) (hP : 0 < phi r (2*r) H) :
    ∃ m : AtomIndex → ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * normalizedEntry a h) = phi r (2*r) (X^h.val*H) / phi r (2*r) H) ∧
      (∑ a, m a * normalizedEntry a 15) ≤ 1/((r:ℚ)-1) := by
  let P := phi r (2*r) H
  let K : Fin (r+1) → ℕ := fun i => r-i.val
  let N := fun i => 2*r-i
  let q := fun i : Fin (r+1) => chooseMoment (N i.val) (K i) 0
  let c := fun i : Fin (r+1) => coeff i.val H * q i / P
  have N_eq (i : Fin (r+1)) : K i+r=N i.val := by
    have := i.isLt
    dsimp [K,N]
    omega
  have qpos (i : Fin (r+1)) : 0<q i := by
    dsimp [q]
    rw [chooseMoment_zero]
    exact_mod_cast Nat.choose_pos (show K i≤N i.val by rw [← N_eq]; omega)
  have hc₀ (i : Fin (r+1)) : 0≤c i :=
    div_nonneg (mul_nonneg (HC i.val) (qpos i).le) hP.le
  have hc₁ : ∑ i,c i=1 := by
    change (∑ i : Fin (r+1), (coeff i.val H * q i) / P) = 1
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    change (∑ i : Fin (r+1), coeff i.val H * chooseMoment (2*r-i.val) (r-i.val) 0) / P = 1
    rw [phi_component_normalization]
    exact div_self hP.ne'
  obtain ⟨m,hm₀,hm₁,M⟩ :=
    atom_convex_hull_of_grouped_components (fun _ : Fin (r+1) => (0 : Fin 1))
      K (fun _ => r) r hr (by intro i; dsimp [K]; omega) (by intro i; omega) c hc₀ hc₁
  refine ⟨fun a => m (0,a),fun a => hm₀ _,?_,?_,?_⟩
  · have Z := hm₁
    rw [Fintype.sum_prod_type] at Z
    simpa using Z
  · intro h hh
    rw [(M 0).1 h hh]
    simp only [ite_true,N_eq]
    rw [phi_monomial_component_sum]
    conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have Q := (qpos i).ne'
    change ((coeff i.val H * q i)/P)*(chooseMoment (N i.val) (K i) h.val / q i) =
      coeff i.val H * chooseMoment (N i.val) (K i) h.val * P⁻¹
    field_simp [Q,hP.ne']
  · rw [(M 0).2]
    simp only [ite_true]
    calc
      _ ≤ ∑ i : Fin (r+1), c i * (1/((r:ℚ)-1)) := by
        apply Finset.sum_le_sum
        intro i hi
        have ⟨_,_,_,_,D⟩ := Exterior.j8_component_parameter (K:=K i) (B:=r)
          (by dsimp [K]; omega) (by omega) hr
        exact mul_le_mul_of_nonneg_left D (hc₀ i)
      _ = _ := by rw [← Finset.sum_mul,hc₁,one_mul]

/-- Single-group normalized forest moment functional for the J5 test.
The last coordinate is the weighted finite-rank correction d. -/
theorem forest_atom_mixture {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) (hP : 0 < momentL G D r 1) :
    ∃ m : AtomIndex → ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * normalizedEntry a h) = momentL G D r (X^h.val) / momentL G D r 1) ∧
      (∑ a, m a * normalizedEntry a 15) ≤ 1/((r:ℚ)-1) := by
  rw [momentL_eq_phi,one_mul] at hP
  obtain ⟨m,hm₀,hm₁,E,D'⟩ :=
    phi_atom_mixture _ hr (coeffNN_forestH hG hm) hP
  refine ⟨m,hm₀,hm₁,?_,D'⟩
  intro h hh
  simpa only [momentL_eq_phi,one_mul] using E h hh

#print axioms forest_atom_mixture


/-- Polynomial form of the J5 forest moment functional for passing from
a coefficient vector of degree at most fourteen to the packed rows. -/
theorem forest_atom_polynomial {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {r : ℕ}
    (m : AtomIndex → ℚ) (hm : ∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * normalizedEntry a h) = momentL G D r (X^h.val) / momentL G D r 1)
    (c : Fin 15 → ℚ) :
    (∑ a, m a * ∑ h : Fin 15, c h * normalizedEntry a (h.castLE (by decide))) =
      momentL G D r (∑ h : Fin 15, PowerSeries.C (c h)*X^h.val) / momentL G D r 1 := by
  simp only [Finset.mul_sum,map_sum]
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  have E := hm (h.castLE (by decide)) (by change h.val≤14; have := h.isLt; omega)
  change ∑ a, m a * normalizedEntry a (h.castLE (by decide)) =
    momentL G D r (X^h.val) / momentL G D r 1 at E
  have cE : C (c h) * X^h.val = c h • X^h.val := by rw [Algebra.smul_def]; rfl
  rw [cE,map_smul,smul_eq_mul, mul_assoc, ← div_eq_mul_inv, ← E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

#print axioms forest_atom_polynomial

/-- The probability functional in manuscript §7 is tilted by one
success: it is L_r(X*f)/L_r(X), not L_r(f)/L_r(1). -/
theorem tilted_forest_atom_mixture {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) (hP : 0 < momentL G D r X) :
    ∃ m : AtomIndex → ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * normalizedEntry a h) = momentL G D r (X*X^h.val) / momentL G D r X) ∧
      (∑ a, m a * normalizedEntry a 15) ≤ 1/((r:ℚ)-1) := by
  let H := forestH G D (2*r:ℤ)
  have hC : CoeffNN (X*H) := by
    intro n
    cases n with
    | zero => simp
    | succ k => simpa only [coeff_succ_X_mul] using coeffNN_forestH hG hm k
  rw [momentL_eq_phi] at hP
  obtain ⟨m,hm₀,hm₁,E,D'⟩ := phi_atom_mixture (X*H) hr hC hP
  refine ⟨m,hm₀,hm₁,?_,D'⟩
  intro h hh
  rw [E h hh, momentL_eq_phi, momentL_eq_phi]
  change phi r (2*r) (X^h.val*(X*H)) / phi r (2*r) (X*H) =
    phi r (2*r) (X*X^h.val*H) / phi r (2*r) (X*H)
  rw [show X^h.val*(X*H)=X*X^h.val*H by ring]

theorem tilted_forest_atom_polynomial {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {r : ℕ}
    (m : AtomIndex → ℚ) (hm : ∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * normalizedEntry a h) = momentL G D r (X*X^h.val) / momentL G D r X)
    (c : Fin 15 → ℚ) :
    (∑ a, m a * ∑ h : Fin 15, c h * normalizedEntry a (h.castLE (by decide))) =
      momentL G D r (X*(∑ h : Fin 15, PowerSeries.C (c h)*X^h.val)) /
        momentL G D r X := by
  simp only [Finset.mul_sum,map_sum]
  rw [Finset.sum_comm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  have E := hm (h.castLE (by decide)) (by change h.val≤14; have := h.isLt; omega)
  change ∑ a, m a * normalizedEntry a (h.castLE (by decide)) =
    momentL G D r (X*X^h.val) / momentL G D r X at E
  have cE : X*(C (c h) * X^h.val) = c h • (X*X^h.val) := by
    rw [Algebra.smul_def]
    change X*(C (c h)*X^h.val)=C (c h)*(X*X^h.val)
    ring
  rw [cE,map_smul,smul_eq_mul, mul_assoc, ← div_eq_mul_inv, ← E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

#print axioms tilted_forest_atom_mixture
#print axioms tilted_forest_atom_polynomial

end HTTrees.Section8
