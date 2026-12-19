module

public import HTTrees.SpectralVarianceTransport

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem avgOn_congr_on (U : Finset V) (k : ℕ) {f g : Finset V→ℝ}
    (h : ∀ A∈U.powersetCard k, f A=g A) :
    avgOn (U.powersetCard k) f = avgOn (U.powersetCard k) g := by
  unfold avgOn
  rw [Finset.sum_congr rfl h]

@[simp] theorem shiftFactor_zero_degree (n : ℕ) (c : ℝ) : shiftFactor n 0 c=1 := by
  simp [shiftFactor]

@[simp] theorem shiftFactor_zero_coefficient (n i : ℕ) : shiftFactor n i 0=1 := by
  simp [shiftFactor]

@[simp] theorem forwardFactor_zero_degree (n k h : ℕ) : forwardFactor n k h 0=1 := by
  simp [forwardFactor,fallingRatio]

/-- Two output variances simultaneously controlled by a single mode-wise budget. -/
theorem spectral_combined_variance_bound (U : Finset V) {k : ℕ} (hkh : 2*k+1≤U.card)
    (c lam W : ℝ) (f : Finset V→ℝ)
    (hm : ∀ i, 1 ≤ i → i ≤ k →
      squaredFactor U.card k k i+lam*(shiftFactor U.card i c)^2*squaredFactor U.card k (k+1) i≤W) :
    let F := correctedOutput U k 0 f
    let G := correctedOutput U k c f
    avgOn (U.powersetCard k) F=avgOn (U.powersetCard k) f ∧
    avgOn (U.powersetCard (k+1)) G=avgOn (U.powersetCard k) f ∧
    varianceOn (U.powersetCard k) F+lam*varianceOn (U.powersetCard (k+1)) G ≤
      W*varianceOn (U.powersetCard k) f := by
  intro F G
  let fk : SliceSpace U k := WithLp.toLp 2 fun B=> f B.val
  obtain ⟨g,hg,h'⟩ := slice_harmonics_span U k fk
  have hf (B : Finset V) (hB : B∈U.powersetCard k) :
      f B=∑ i∈Finset.range (k+1), liftSlice i (g i) B := h' ⟨B,hB⟩
  have hU : 0<U.card := by omega
  have ma : avgOn (U.powersetCard k) f=g 0 ∅ := by
    have H := avgOn_harmonic_sum U (q:=k) (k:=k) le_rfl (by omega) g (fun _=>1) hg
    rw [avgOn_congr_on U k hf]
    simpa only [one_mul] using H
  refine ⟨?_,?_,?_⟩
  · rw [ma,avgOn_congr_on U k (correctedOutput_harmonic_sum U (by omega) hU 0 g hg f hf),
      avgOn_harmonic_sum U le_rfl (by omega) g _ hg]
    simp
  · rw [ma,avgOn_congr_on U (k+1) (correctedOutput_harmonic_sum U (by omega) hU c g hg f hf),
      avgOn_harmonic_sum U (Nat.le_succ k) (by omega) g _ hg]
    simp
  · have E := varianceOn_harmonic_sum U (q:=k) (k:=k) le_rfl (by omega) g (fun _=>1) hg
    simp only [one_mul,one_pow] at E
    rw [varianceOn_congr_on U k hf,E]
    rw [correctedOutput_variance U (by omega) hU le_rfl 0 g hg f hf,
      correctedOutput_variance U (by omega) hU (Nat.le_succ k) c g hg f hf]
    simp only [shiftFactor_zero_coefficient,one_pow,one_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    have R := mul_le_mul_of_nonneg_right (hm i (by omega) (by omega))
      (sliceDot_nonnegative U k (liftSlice i (g i)))
    convert R using 1; ring

noncomputable def familyIndicator (D : Finset (Finset V)) (A : Finset V) : ℝ :=
  if A∈D then 1 else 0

theorem avgOn_familyIndicator (D A : Finset (Finset V)) (h : A⊆D) :
    avgOn D (familyIndicator A)=(A.card:ℝ)/D.card := by
  unfold avgOn familyIndicator
  have E : D.filter (·∈A)=A := by
    ext B
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hB=>⟨h hB,hB⟩⟩
  rw [← Finset.sum_filter,E,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem varianceOn_familyIndicator (D A : Finset (Finset V)) :
    varianceOn D (familyIndicator A)=avgOn D (familyIndicator A)*
      (1-avgOn D (familyIndicator A)) := by
  have E : (fun B=>familyIndicator A B^2)=familyIndicator A := by
    funext B
    unfold familyIndicator
    split <;> simp
  rw [varianceOn,E]
  ring

/-- The nonboundary projected cross-family odds bound, with only the
scalar (mode-by-mode) numerical comparison as a hypothesis. -/
theorem spectral_cross_family_odds (U : Finset V) {k : ℕ} (hkh : 2*k+1≤U.card)
    (A H J : Finset (Finset V))
    (hA : A⊆U.powersetCard k) (hH : H⊆U.powersetCard k) (hJ : J⊆U.powersetCard (k+1))
    (a_lt : A.card<(U.powersetCard k).card) (h_lt : H.card<(U.powersetCard k).card)
    (j_lt : J.card<(U.powersetCard (k+1)).card)
    (hcH : ∀ a∈A, ∀ b∈H, ¬Disjoint a b)
    (hcJ : ∀ a∈A, ∀ b∈J, 2≤(a∩b).card)
    (c lam W : ℝ) (hlam : 0≤lam) (hW : 0≤W)
    (hm : ∀ i, 1 ≤ i → i ≤ k →
      squaredFactor U.card k k i+lam*(shiftFactor U.card i c)^2*squaredFactor U.card k (k+1) i≤W) :
    odds ((A.card:ℝ)/(U.powersetCard k).card) *
      (odds ((H.card:ℝ)/(U.powersetCard k).card)+lam*odds ((J.card:ℝ)/(U.powersetCard (k+1)).card)) ≤ W := by
  rw [← avgOn_familyIndicator _ _ hA]
  let a := avgOn (U.powersetCard k) (familyIndicator A)
  have a0 : 0≤a := by dsimp only [a]; rw [avgOn_familyIndicator _ _ hA]; positivity
  by_cases ez : a=0
  · change odds a * _ ≤ W
    simpa [ez,odds] using hW
  have ap : 0<a := lt_of_le_of_ne a0 (Ne.symm ez)
  have au : a<1 := by
    dsimp only [a]
    rw [avgOn_familyIndicator _ _ hA]
    have p : (0:ℝ)<(U.powersetCard k).card := by exact_mod_cast (show 0<(U.powersetCard k).card by omega)
    rw [div_lt_one p]
    exact_mod_cast a_lt
  let F := correctedOutput U k 0 (familyIndicator A)
  let G := correctedOutput U k c (familyIndicator A)
  obtain ⟨mF,mG,sv⟩ := spectral_combined_variance_bound U hkh c lam W (familyIndicator A) hm
  have hF (B : Finset V) (hB : B∈H) : F B=0 := by
    have e : johnsonCorrect U k 0 (familyIndicator A)=familyIndicator A := by
      funext B
      simp [johnsonCorrect]
    unfold F correctedOutput
    rw [e]
    apply disjointAverage_zero_of_cross
    intro T hT h
    exact ite_eq_right fun ht=>hcH T ht B hB h
  have hG (B : Finset V) (hB : B∈J) : G B=0 := by
    apply corrected_disjoint_zero_of_cross_two
    intro T hT h
    exact ite_eq_right fun ht=> (not_le_of_gt (show (T∩B).card<2 by omega)) (hcJ T ht B hB)
  have bF := variance_lower_of_zero_set hH h_lt F hF
  have bG := variance_lower_of_zero_set hJ j_lt G hG
  change avgOn (U.powersetCard k) F=a at mF
  change avgOn (U.powersetCard (k+1)) G=a at mG
  change varianceOn (U.powersetCard k) F+lam*varianceOn (U.powersetCard (k+1)) G ≤ _ at sv
  rw [mF] at bF
  rw [mG] at bG
  rw [varianceOn_familyIndicator] at sv
  exact odds_combined_spectral ap au hlam bF bG (by simpa only [mul_comm W] using sv)

#print axioms spectral_cross_family_odds
end HTTrees
