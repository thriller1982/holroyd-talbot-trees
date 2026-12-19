module

public import HTTrees.QuotaAdmissibleCut
public import HTTrees.CrossLexQuota
public import HTTrees.ShiftWeighted

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem terminalMass_one {n : ℕ} (k : ℕ) (Q : Finset (Finset (Fin n))) :
    terminalMass k (fun e => coeff e (1 : ℚ⟦X⟧)) Q=(Q.card : ℚ) := by
  unfold terminalMass
  have H (A : Finset (Fin n)) :
      (∑ e ∈ Finset.range (k+1),if (lowerBlock n e)ᶜ⊆A then coeff e (1 : ℚ⟦X⟧) else 0)=1 := by
    have H0 : lowerBlock n 0=Finset.univ := by ext x; simp [lowerBlock,x.isLt]
    rw [Finset.sum_eq_single 0]
    · simp [H0]
    · intro e he he0; simp [coeff_one,he0]
    · simp
  simp only [H,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem exists_quotaAdmissibleCut_card {p q u : ℕ} (hq : 0<q) (hu : u≤(p+q).choose p) :
    ∃ t : ℕ,t≤2^(p+q) ∧ QuotaAdmissibleCut p q ((t : ℚ)/2^(p+q)) ∧ (cutLayer (p+q) p t).card=u := by
  obtain ⟨s,hs,H⟩ := exists_quotaAdmissibleCut_of_count hu
  obtain ⟨t,ht,he⟩ := hs.dyadic
  subst s
  rw [quotaPrefixMass_eq_cutLayer rfl hq ht,terminalMass_one] at H
  exact ⟨t,ht,hs,by exact_mod_cast H⟩

/-- Strengthen the ordinary cross-lex bound: the cut can be taken
admissible relative to both base quotas. -/
theorem shifted_crossLex_admissible_cut {P Q X Y : Finset (Finset ℕ)} {p q : ℕ}
    (hp : 0<p) (hq : 0<q)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (p+q))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (p+q))
    (hX : X⊆P) (hY : Y⊆Q) (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    (hrX : ∀ A∈X,A.card=p) (hrY : ∀ B∈Y,B.card=q)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) :
    ∃ s, QuotaAdmissibleCut p q s ∧
      (X.card : ℚ)≤quotaPrefixMass (shiftedNormalized P (p+q)) p q s ∧
      (Y.card : ℚ)≤quotaPrefixMass (shiftedNormalized Q (p+q)) q p (1-s) := by
  let n := p+q
  let u := (projectedFamily X p q).card
  have hc := projectedFamily_card_cross hsX hsY hrX hrY hCross
  have hu : u≤n.choose p := by dsimp [u,n]; omega
  obtain ⟨t,ht,hcut,htc⟩ := exists_quotaAdmissibleCut_card hq hu
  let t' := 2^n-t
  have ht' : t'≤2^n := Nat.sub_le ..
  have Hc := cutLayer_complement_card (n:=n) (k:=p) (by dsimp [n]; omega) ht
  change _+(cutLayer n (n-p) t').card=_ at Hc
  rw [htc,show n-p=q by dsimp [n]; omega] at Hc
  have Hc' : (projectedFamily Y q p).card≤(cutLayer n q t').card := by dsimp [u,n] at *; omega
  let s : ℚ := (t : ℚ)/2^n
  have hsc : 1-s=(t' : ℚ)/2^n := by
    dsimp [s,t']
    rw [Nat.cast_sub ht,Nat.cast_pow,Nat.cast_ofNat]
    field_simp; rfl
  refine ⟨s,hcut,?_,?_⟩
  · exact projected_bound_at_cut rfl (by omega) hq ht hdP hsP heP hX hsX hrX htc.ge
  · rw [hsc]
    have hm : n=q+p := by dsimp [n]; omega
    exact projected_bound_at_cut hm (by omega) hp ht' hdQ hsQ
      (by rwa [← hm]) hY hsY hrY Hc'

private theorem simplex_downward (n : ℕ) : DownwardFaces (Finset.range n).powerset :=
  fun A hA _ he => Finset.mem_powerset.mpr (he.trans (Finset.mem_powerset.mp hA))

private theorem simplex_extends {m n : ℕ} (hm : m≤n) : FacesExtendTo (Finset.range n).powerset m := by
  intro A hA hcard
  have hAa := Finset.mem_powerset.mp hA
  have H : ((Finset.range n)\A).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have H := Finset.sdiff_eq_empty_iff_subset.mp he
    have HC := Finset.card_le_card H
    rw [Finset.card_range] at HC
    omega
  obtain ⟨x,hx⟩ := H
  exact ⟨x,(Finset.mem_sdiff.mp hx).2,
    Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,hAa⟩)⟩

theorem shiftedNormalized_simplex {m n : ℕ} (hm : m≤n) :
    shiftedNormalized (Finset.range n).powerset m = (geom 1)^(n-m) := by
  have H : (∑ A ∈ (Finset.range n).powerset,ratio^A.card)=(1+ratio)^n := by
    simpa [add_comm] using (Finset.prod_add (fun _ : ℕ => ratio) (fun _ : ℕ => (1 : ℚ⟦X⟧)) (Finset.range n)).symm
  rw [shiftedNormalized,H,one_add_ratio_eq_geom,
    ← show m+(n-m)=n by omega,pow_add,← mul_assoc,← mul_pow,q_mul_geom,one_pow,one_mul,Nat.add_sub_cancel_left]

/-- Pairwise near-cross compatibility in the nonzero slices:
their laws are the corresponding large simplex laws at the two
complementary cuts, even with extra forced terminal successes. -/
theorem nearLex_pair_cut {X Y : Finset (Finset ℕ)} {p q a c d e : ℕ}
    (hX : X⊆(Finset.range (p+q+c)).powerset) (hY : Y⊆(Finset.range (p+q+e)).powerset)
    (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    (hrX : ∀ A∈X,A.card=p) (hrY : ∀ B∈Y,B.card=q)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) :
    ∃ s, QuotaAdmissibleCut p q s ∧
      (X.card : ℚ)≤quotaPrefixMass (PowerSeries.X^a : ℚ⟦X⟧) (p+a) (q+c) s ∧
      (Y.card : ℚ)≤quotaPrefixMass (PowerSeries.X^d : ℚ⟦X⟧) (q+d) (p+e) (1-s) := by
  have Hcard (U : Finset (Finset ℕ)) (k b : ℕ)
      (hs : U⊆(Finset.range (k+b)).powerset) (hr : ∀ A∈U,A.card=k) :
      U.card≤(k+b).choose k := by
    have Hs : U⊆(Finset.range (k+b)).powersetCard k :=
      fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (hs hA),hr A hA⟩
    simpa using Finset.card_le_card Hs
  have Hmono (k b a : ℕ) : quotaWeight (PowerSeries.X^a) (k+a) b = ((k+b).choose k : ℚ) := by
    unfold quotaWeight
    have H := phi_X_pow_mul k (k+b) a 1
    rw [mul_one,show k+b+a=k+a+b by omega,phi_one] at H
    exact H
  by_cases hx : X=∅
  · refine ⟨0,.zero p q,by simp [hx,quotaPrefixMass_at_zero],?_⟩
    rw [sub_zero,quotaPrefixMass_at_one,Hmono]
    exact_mod_cast Hcard Y q (p+e) (by rwa [← Nat.add_assoc,Nat.add_comm q p]) hrY
  by_cases hy : Y=∅
  · refine ⟨1,.one p q,?_,by simp [hy,quotaPrefixMass_at_zero]⟩
    rw [quotaPrefixMass_at_one,Hmono]
    exact_mod_cast Hcard X p (q+c) (by rwa [← Nat.add_assoc]) hrX
  have hp : 0<p := by
    by_contra! h
    obtain ⟨A,hA⟩ := Finset.nonempty_iff_ne_empty.mpr hx
    obtain ⟨B,hB⟩ := Finset.nonempty_iff_ne_empty.mpr hy
    have HC := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h ▸ hrX A hA)
    exact hCross A hA B hB (by simp [HC])
  have hq : 0<q := by
    by_contra! h
    obtain ⟨A,hA⟩ := Finset.nonempty_iff_ne_empty.mpr hx
    obtain ⟨B,hB⟩ := Finset.nonempty_iff_ne_empty.mpr hy
    have HC := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h ▸ hrY B hB)
    exact hCross A hA B hB (by simp [HC])
  obtain ⟨s,hs,hL,hR⟩ := shifted_crossLex_admissible_cut hp hq
    (simplex_downward _) (shiftedFaces_powerset_range _) (simplex_extends (Nat.le_add_right _ _))
    (simplex_downward _) (shiftedFaces_powerset_range _) (simplex_extends (Nat.le_add_right _ _))
    hX hY hsX hsY hrX hrY hCross
  rw [shiftedNormalized_simplex (Nat.le_add_right _ c),Nat.add_sub_cancel_left] at hL
  rw [shiftedNormalized_simplex (Nat.le_add_right _ e),Nat.add_sub_cancel_left] at hR
  exact ⟨s,hs,hs.mass_monomial_transport a c ▸ hL,hs.compl.mass_monomial_transport d e ▸ hR⟩

#print axioms nearLex_pair_cut

end HTTrees
