module

public import HTTrees.TreeSecondBandCuts
public import HTTrees.TreeInitialPairDyadicGrid

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Evaluate each J5 ambient grading at a dyadic endpoint. In the upper
grading the nominal inverse success factor has already canceled. -/
theorem second_band_dyadic_moments {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (D : Finset V) {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    let H := forestH G D (2*r:ℤ)
    let L := initialGridPoly d i
    let s := (i:ℚ)/2^d
    atomicQuotaMass H (r-2) r s=momentL G D r (X^2*L) ∧
    atomicQuotaMass H (r-1) (r-1) s=momentL G D r (X*(1-X)*L) ∧
    atomicQuotaMass H r (r-2) s=momentL G D r ((1-X)^2*L) := by
  let H := forestH G D (2*r:ℤ)
  let L := initialGridPoly d i
  let s := (i:ℚ)/2^d
  change atomicQuotaMass H (r-2) r s=momentL G D r (X^2*L) ∧
    atomicQuotaMass H (r-1) (r-1) s=momentL G D r (X*(1-X)*L) ∧
    atomicQuotaMass H r (r-2) s=momentL G D r ((1-X)^2*L)
  have Z (u v : ℕ) (hu : u≤2) (hv : v≤2) :
      momentL G D r ((X^u*(1-X)^v)*L)=atomicQuotaMass H (r-u) (r-v) s := by
    have I := initial_grid_mass_eq_phi H d i (K:=r-u) (B:=r-v) hi (by omega) (by omega)
    rw [momentL_eq_phi,show (X^u*(1-X)^v)*L*H=(X^u*(1-X)^v)*(H*L) by ring]
    have K := HTTrees.phi_pow_prefix (H*L) r r (i:=u) (j:=v) (by omega) (by omega)
    rw [show r+r=2*r by omega,quotaWeight] at K
    rw [K]
    exact I.symm
  have P := (Z 2 0 (by decide) (by decide)).symm
  have Q := (Z 1 1 (by decide) (by decide)).symm
  have R := (Z 0 2 (by decide) (by decide)).symm
  simp only [Nat.sub_zero,pow_zero,pow_one,mul_one,one_mul] at P Q R
  exact ⟨P,Q,R⟩

#print axioms second_band_dyadic_moments

/-- The box relaxation of the two J5 cuts. The ordinary variables
are the first image and first kernel ranks of the second contraction. -/
theorem second_band_box_capacities {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) {s t : ℚ}
    {x₁ x₂ w₀ w₁ : ℚ}
    (hx₁ : x₁≤atomicQuotaMass (forestH G D (2*r:ℤ)) (r-2) r s)
    (hx₂ : x₂≤atomicQuotaMass (forestH G D (2*r:ℤ)) (r-1) (r-1) t)
    (hw₀ : w₀≤atomicQuotaMass (forestH G D (2*r:ℤ)) r (r-2) (1-s))
    (hw₁ : w₁≤atomicQuotaMass (forestH G D (2*r:ℤ)) (r-1) (r-1) (1-t))
    {d p q u v : ℕ} (dd : d≤12) (pd : p≤2^d) (qd : q≤2^d) (ud : u≤2^d) (vd : v≤2^d)
    (sp : s≤(p:ℚ)/2^d) (tq : t≤(q:ℚ)/2^d)
    (su : 1-s≤(u:ℚ)/2^d) (tv : 1-t≤(v:ℚ)/2^d) :
    x₁≤momentL G D r (X^2*initialGridPoly d p) ∧
    x₂≤momentL G D r (X*(1-X)*initialGridPoly d q) ∧
    w₀≤momentL G D r ((1-X)^2*initialGridPoly d u) ∧
    w₁≤momentL G D r (X*(1-X)*initialGridPoly d v) := by
  have H := coeffNN_forestH hG hm
  exact ⟨(hx₁.trans ((atomicQuotaMass_mono H _ _) sp)).trans_eq (second_band_dyadic_moments G D hr dd pd).1,
    (hx₂.trans ((atomicQuotaMass_mono H _ _) tq)).trans_eq (second_band_dyadic_moments G D hr dd qd).2.1,
    (hw₀.trans ((atomicQuotaMass_mono H _ _) su)).trans_eq (second_band_dyadic_moments G D hr dd ud).2.2,
    (hw₁.trans ((atomicQuotaMass_mono H _ _) tv)).trans_eq (second_band_dyadic_moments G D hr dd vd).2.1⟩

#print axioms second_band_box_capacities

end HTTrees.Exterior
