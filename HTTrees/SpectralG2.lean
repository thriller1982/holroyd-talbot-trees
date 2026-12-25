module

public import HTTrees.SpectralProjectionProper
public import HTTrees.SpectralG3
public import HTTrees.SpectralAverage

@[expose] public section

namespace HTTrees

open scoped BigOperators

noncomputable def spectralMean (P F : Finset (Finset ℕ)) (s q : ℕ) : ℚ :=
  (∑ j∈Finset.range (s+1), spectralBaseWeight P s s j*spectralDensity F q s j)/
    (∑ j∈Finset.range (s+1), spectralBaseWeight P s s j)

theorem spectral_G2_counts {P A H J : Finset (Finset ℕ)} {s : ℕ} (hs : 2 ≤ s)
    (hP₁ : DownwardFaces P) (hP₂ : ShiftedFaces P) (hP₃ : FacesExtendTo P (2*s))
    (hA : A⊆P) (hH : H⊆P) (hJ : J⊆P)
    (sA : ShiftedFaces A) (sH : ShiftedFaces H) (sJ : ShiftedFaces J)
    (rA : ∀ C∈A,C.card=s) (rH : ∀ C∈H,C.card=s) (rJ : ∀ C∈J,C.card=s+1)
    (bp : 0<∑ j∈Finset.range (s+1), spectralBaseWeight P s s j) :
    let B := ∑ j∈Finset.range (s+1), spectralBaseWeight P s s j
    let C := ∑ j∈Finset.range (s+2), spectralBaseWeight P (s+1) s j
    (A.card:ℚ) ≤ B*spectralMean P A s s ∧
    (H.card:ℚ)+J.card ≤ B*spectralMean P H s s+C*spectralMean P J s (s+1) := by
  intro B C
  have E (F : Finset (Finset ℕ)) (q : ℕ) :
      B*spectralMean P F s q=
        ∑ j∈Finset.range (s+1), spectralBaseWeight P s s j*spectralDensity F q s j := by
    unfold spectralMean
    change B*(_/B)=_
    exact mul_div_cancel₀ _ (show B≠0 from bp.ne')
  have HA := spectral_count_by_density (by omega : s ≤ 2*s) hP₁ hP₂ hP₃ hA sA rA
  have HH := spectral_count_by_density (by omega : s ≤ 2*s) hP₁ hP₂ hP₃ hH sH rH
  have HJ := spectral_count_by_density (by omega : s+1 ≤ 2*s) hP₁ hP₂ hP₃ hJ sJ rJ
  have W := spectral_weighted_upper_rank hs sJ (P:=P)
  have JW : (J.card:ℚ) ≤ C*spectralMean P J s (s+1) := by
    apply HJ.trans
    have Bp : 0<B := bp
    apply (mul_le_mul_iff_right₀ Bp).mp
    rw [show B*(C*spectralMean P J s (s+1))=C*(B*spectralMean P J s (s+1)) by ring,E]
    exact W
  rw [E,E]
  exact ⟨HA,add_le_add HH JW⟩

noncomputable def spectralOutputBudget (P : Finset (Finset ℕ)) (s : ℕ) : ℚ :=
  (∑ j∈Finset.range (s+1), (spectralBaseWeight P s s j*
      (((s-j:ℕ):ℚ)/s)^2 + (17/4)*(spectralBaseWeight P s s j)*(((s-j:ℕ):ℚ)/s)^8))/
    (∑ j∈Finset.range (s+1), spectralBaseWeight P s s j)

theorem spectral_G3_average {P A H J : Finset (Finset ℕ)} {s : ℕ} (hs : 61 ≤ s)
    (aN : A.Nonempty) (hN : H.Nonempty∨J.Nonempty)
    (sA : ShiftedFaces A) (sH : ShiftedFaces H) (sJ : ShiftedFaces J)
    (rA : ∀ C∈A,C.card=s) (rH : ∀ C∈H,C.card=s) (rJ : ∀ C∈J,C.card=s+1)
    (crH : ∀ C∈A, ∀ T∈H, 1 ≤ (C∩T).card) (crJ : ∀ C∈A,∀ T∈J,2 ≤ (C∩T).card)
    (bp : 0<∑ j∈Finset.range (s+1), spectralBaseWeight P s s j)
    (mode : ∀ k, 0<k → k<s → ∀ i, 1 ≤ i → i ≤ k →
      spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
       ≤  ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8) :
    spectralMean P A s s < 1 ∧ spectralMean P H s s < 1 ∧ spectralMean P J s (s+1) < 1 ∧
    odds (spectralMean P A s s)*
      (odds (spectralMean P H s s)+(17/4)*odds (spectralMean P J s (s+1)))  ≤  spectralOutputBudget P s := by
  let D := Finset.range (s+1)
  let W := spectralBaseWeight P s s
  let B := ∑ j∈D, W j
  let p (j : ℕ) := W j/B
  let fa (j : ℕ) := spectralDensity A s s (min j s)
  let fh (j : ℕ) := spectralDensity H s s (min j s)
  let fj (j : ℕ) := spectralDensity J (s+1) s (min j (s+1))
  have p0 (j : ℕ) : 0 ≤ p j := by unfold p W spectralBaseWeight; exact div_nonneg (by positivity) bp.le
  have p1 : ∑ j∈D, p j=1 := by unfold p; rw [←Finset.sum_div]; exact div_self bp.ne'
  have proj {F : Finset (Finset ℕ)} {q : ℕ} (hq : s ≤ q) :
      ∑ j∈D, p j*spectralDensity F q s (min j q)=spectralMean P F s q := by
    unfold spectralMean p
    rw [Finset.sum_congr rfl (fun j hj=>by
      have hh : j ≤ q := by dsimp [D] at hj; have := Finset.mem_range.mp hj; omega
      rw [min_eq_left hh,div_mul_eq_mul_div₀]),←Finset.sum_div]
  have C0 := boundary_projected_proper (Finset.range (2*s)) s (by omega) (Finset.card_range _)
    (spectralProjection A s s 0) (spectralProjection H s s 0) (spectralProjection J (s+1) s 0)
    (spectralProjection_nonempty_zero sA aN (by omega) rA)
    (hN.elim (fun h=>Or.inl (spectralProjection_nonempty_zero sH h (by omega) rH))
      (fun h=>Or.inr (spectralProjection_nonempty_zero sJ h (by omega) rJ)))
    (by simpa only [Nat.sub_zero] using spectralProjection_subset_slice A s s 0)
    (by simpa only [Nat.sub_zero] using spectralProjection_subset_slice H s s 0)
    (by simpa only [Nat.sub_zero] using spectralProjection_subset_slice J (s+1) s 0)
    (spectralProjection_cross sH (by omega) (by omega) (by omega) crH)
    (spectralProjection_cross sJ (by omega) (by omega) (by omega) crJ)
  have nonneg (F : Finset (Finset ℕ)) (q j : ℕ) : 0 ≤ spectralDensity F q s j := by
    unfold spectralDensity; positivity
  have FA := spectralDensity_antitone_clamp sA (by omega : 2 ≤ s) (by omega : s ≤ s+1)
  have FH := spectralDensity_antitone_clamp sH (by omega : 2 ≤ s) (by omega : s ≤ s+1)
  have FJ := spectralDensity_antitone_clamp sJ (by omega : 2 ≤ s) le_rfl
  have ua : ∀ i,fa i<1 := fun i=>spectralDensity_lt_one_of_zero sA (by omega) (by omega) (min_le_right _ _) C0.1
  have uh : ∀ i,fh i<1 := fun i=>spectralDensity_lt_one_of_zero sH (by omega) (by omega) (min_le_right _ _) C0.2.1
  have uj : ∀ i,fj i<1 := fun i=>spectralDensity_lt_one_of_zero sJ (by omega) le_rfl (min_le_right _ _) C0.2.2
  have av (f : ℕ→ℚ) (hf : Antitone f) (h0 : ∀ i,0 ≤ f i) (h1 : f 0<1) :
      0 ≤ ∑ j∈D,p j*f j ∧ (∑ j∈D,p j*f j)<1 := by
    refine ⟨Finset.sum_nonneg fun j _=>mul_nonneg (p0 j) (h0 j),?_⟩
    have E := Finset.sum_le_sum (s:=D) (fun j _=>mul_le_mul_of_nonneg_left (hf (Nat.zero_le j)) (p0 j))
    rw [← Finset.sum_mul,p1,one_mul] at E
    exact E.trans_lt h1
  have ea : ∑ j∈D,p j*fa j=spectralMean P A s s := proj le_rfl
  have eh : ∑ j∈D,p j*fh j=spectralMean P H s s := proj le_rfl
  have ej : ∑ j∈D,p j*fj j=spectralMean P J s (s+1) := proj (by omega)
  have ha := av fa FA (fun j=>nonneg A _ _) (ua 0)
  have hh := av fh FH (fun j=>nonneg H _ _) (uh 0)
  have hj := av fj FJ (fun j=>nonneg J _ _) (uj 0)
  rw [ea] at ha
  rw [eh] at hh
  rw [ej] at hj
  let z (j : ℕ) : ℚ := (((s-j:ℕ):ℚ)/s)^2+(17/4)*(((s-j:ℕ):ℚ)/s)^8
  have L (j : ℕ) (hj : j∈D) : odds (fa j)*(odds (fh j)+(17/4)*odds (fj j)) ≤ z j := by
    have js : j ≤ s := by dsimp [D] at hj; have := Finset.mem_range.mp hj; omega
    let U := Finset.range (2*s-j)
    have Uc : U.card=(s-j)+s := by simp [U]; omega
    have jj : min j (s+1)=j := min_eq_left (by omega)
    have jk : min j s=j := min_eq_left js
    have qr : s+1-j=(s-j)+1 := by omega
    have ca := spectralProjection_subset_slice A s s j
    have ch := spectralProjection_subset_slice H s s j
    have cj := spectralProjection_subset_slice J (s+1) s j
    have hlt (F : Finset (Finset ℕ)) (q : ℕ) (hq : q ≤ s+1) (hf : spectralDensity F q s j<1) :
        (spectralProjection F q s j).card<((Finset.range (2*s-j)).powersetCard (q-j)).card := by
      have P : 0<((2*s-j).choose (q-j):ℚ) := by
        exact_mod_cast Nat.choose_pos (show q-j≤2*s-j by omega)
      rw [spectralDensity,div_lt_one P] at hf
      simpa only [Finset.card_powersetCard,Finset.card_range] using (show _ < _ by exact_mod_cast hf :
        (spectralProjection F q s j).card < (2*s-j).choose (q-j))
    have R := spectral_G3 U Uc (by omega : s-j ≤ s) (by omega : 0<s)
      _ _ _ ca ch (by simpa only [qr] using cj)
      (hlt A s (by omega) (by simpa only [fa,jk] using ua j))
      (hlt H s (by omega) (by simpa only [fh,jk] using uh j))
      (by simpa only [qr] using hlt J (s+1) le_rfl (by simpa only [fj,jj] using uj j))
      (fun C hc T ht dis=>by
        have E := spectralProjection_cross sH js js (by omega) crH C hc T ht
        simp [Finset.disjoint_iff_inter_eq_empty.mp dis] at E)
      (spectralProjection_cross sJ js (by omega) (by omega) crJ)
      (fun hk hks i hi hik=>mode _ hk hks i hi hik)
    simpa only [fa,fh,fj,jk,jj,U,spectralDensity,Finset.card_powersetCard,Finset.card_range,←qr,z] using R
  refine ⟨ha.2,hh.2,hj.2,?_⟩
  apply (odds_average_bound D p fa fh fj z _ _ _ (17/4) (fun j _=>p0 j) p1
    FA FH FJ ua uh uj ha.1 ha.2 hh.1 hh.2 hj.1 hj.2 ea eh ej (by norm_num) L).trans
  unfold spectralOutputBudget
  have E : ∑ j∈D,p j*z j =
      (∑ j∈D,(W j*(((s-j:ℕ):ℚ)/s)^2+(17/4)*W j*(((s-j:ℕ):ℚ)/s)^8))/B := by
    rw [Finset.sum_congr rfl (g:=fun j=>(W j*(((s-j:ℕ):ℚ)/s)^2+
      (17/4)*W j*(((s-j:ℕ):ℚ)/s)^8)/B) (fun j _=>by dsimp only [p,z]; ring),← Finset.sum_div]
  exact E.le

#print axioms spectral_G2_counts
#print axioms spectral_G3_average
end HTTrees
