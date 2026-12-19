module

public import HTTrees.ForestOneDirectArm
public import HTTrees.ForestOneDirectStarSum

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {ι : Type*} [DecidableEq ι]

/-- Complete analytic one-direct-leaf calculation once the graph has
been factored into stars and the parent-side branch. -/
theorem one_direct_stars (s : Finset ι) (ell : ι → ℕ) (n h : ℚ)
    (hlarge : ∃ i ∈ s, 0 < ell i) (hD : s.card ≤ (∑ i ∈ s,ell i)+1)
    (hindex : (∑ i ∈ s, ((ell i : ℚ)+1))+n = h-1)
    (P Q R : ℚ⟦X⟧) (hP : P=(1-X)*Q+X*R) (hPN : CoeffNN P) (hQ : CoeffNN Q)
    (hR : CoeffNN R) (hQR : CoeffNN (Q-R))
    (hEP : SmoothNN (differentialE n P)) (hEQ : SmoothNN (differentialE n Q)) :
    SmoothNN (differentialE h
      ((∏ i ∈ s,(ArmKind.star (ell i)).P)*P+X*geom 1^((∑ i ∈ s,ell i)-1)*Q)) := by
  let g := s.card
  let d := (∑ i ∈ s,ell i)-1
  let A := ∏ i ∈ s,(ArmKind.star (ell i)).P
  let nA := ∑ i ∈ s,((ell i : ℚ)+1)
  have hg : 1 ≤ g := by obtain ⟨i,hi,_⟩ := hlarge; exact Finset.card_pos.mpr ⟨i,hi⟩
  have hdpos : 1 ≤ ∑ i ∈ s,ell i := by
    obtain ⟨i,hi,hl⟩ := hlarge
    exact hl.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le _) hi)
  have hd : d+1 = ∑ i ∈ s,ell i := by dsimp [d]; omega
  have hgd : g≤d+2 := by change g ≤ _ at hD; omega
  have hdc : (d : ℚ)+1 = ∑ i ∈ s,(ell i : ℚ) := by exact_mod_cast hd
  have hindexB : (d : ℚ)+n=h-(g : ℚ)-2 := by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← hdc] at hindex
    change (d : ℚ)+1+(g : ℚ)+n=h-1 at hindex
    linarith
  have hA : CoeffNN A := coeffNN_prod _ _ (fun i _ => (ArmKind.star (ell i)).coeffNN_P)
  have hB : (∏ i ∈ s,(ArmKind.star (ell i)).R)=geom 1^(d+1) := by
    change (∏ i ∈ s,geom 1^ell i)=_
    rw [Finset.prod_pow_eq_pow_sum,hd]
  have HE := one_direct_star_sum s ell hlarge
  change SmoothNN (differentialE nA A-(A-(∏ i ∈ s,(ArmKind.star (ell i)).R)) -
    (C ((g : ℚ)+2)*X-C (g : ℚ)*C (1/3)*X^2)*(∏ i ∈ s,(ArmKind.star (ell i)).R)) at HE
  rw [hB] at HE
  exact one_direct_leaf_assemble nA n h g d hg hgd A P Q R hindex hindexB hA hPN hQ hR hP hQR hEP hEQ HE

#print axioms one_direct_stars

end HTTrees.ForestAnalytic
