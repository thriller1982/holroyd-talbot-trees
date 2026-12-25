module

public import HTTrees.PivotalFamilyBound
public import HTTrees.ShiftedHeadDeletion
public import HTTrees.ShiftedForestQuota
public import HTTrees.PrefixCapAssemble

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Section 3's pivotal bound for a shifted two-intersecting family in
the first-vertex deletion of a shifted forest complex. Only the finite
usable coefficients of the deletion's normalized series are identified
with the original forest series. -/
theorem forest_pivotal_family_bound {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card)
    {P A : Finset (Finset ℕ)} (hdP : DownwardFaces P) (hsP : ShiftedFaces P)
    (heP : FacesExtendTo P (2*r))
    (hface : ∀ i,(shiftedRank P i).card=(Exterior.degreeFaces G D i).card)
    (hA : A⊆headDeletion P) (hsA : ShiftedFaces A)
    (hA₂ : TwoIntersecting A) (hrA : ∀ S∈A,S.card=r) :
    (A.card : ℚ)≤momentL G D r ((1-X)*pivotalUpper) := by
  let H := forestH G D (2*r)
  have heN : ((2*r : ℕ) : ℤ)=2*(r : ℤ) := by push_cast; rfl
  have heS : shiftedNormalized P (2*r)=H := by
    rw [shiftedNormalized_eq_forestH G D P (2*r) hface,heN]
  have hM : r+(r-1)=2*r-1 := by omega
  have hcoeff (i : ℕ) (hi : i ≤ r) :
      coeff i (shiftedNormalized (headDeletion P) (r+(r-1)))=coeff i H := by
    rw [hM,headDeletion_normalized_coeff hdP hsP heP (by omega),heS]
  have hH : CoeffNN H := coeffNN_forestH hG hm
  have hSmooth (j : ℕ) (hj : j ≤ r) : SmoothNN (differentialE (2*(j : ℚ)) H) := by
    apply forest_differential_lower hG D hm
    have H₁ : (j : ℚ)≤r := by exact_mod_cast hj
    have H₂ : (4 : ℚ)*r≤D.card := by exact_mod_cast hD
    push_cast
    linarith
  have HB := pivotal_family_bound hr (headDeletion_downward hdP) (headDeletion_shifted hsP)
    (hM.symm ▸ headDeletion_extends hdP hsP heP) hH hcoeff hSmooth hA hsA hA₂ hrA
  have Hphi (F : ℚ⟦X⟧) :
      phi r (2*r-1) (F*shiftedNormalized (headDeletion P) (2*r-1))=phi r (2*r-1) (F*H) := by
    apply phi_congr_prefix
    intro i hi
    apply coeff_congr_prefix_mul_left
    intro j hj
    exact hM ▸ hcoeff j (hj.trans hi)
  rw [Hphi,Hphi] at HB
  exact HB.trans (forest_pivotalUpper_max_bound hG D hm (by omega))

#print axioms forest_pivotal_family_bound

end HTTrees
