module

public import HTTrees.NearLexFibre
public import HTTrees.NearLexSlices
public import HTTrees.QuotaFaceWord
public import HTTrees.CappedCrossComplement

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

def nearLexSlice (X : Finset (Finset ℕ)) (k b i : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (k+b-i-1)).powersetCard (k-i)).filter (fun A => A∪highBlock (k+b) i∈X)

theorem mem_nearLexSlice {X : Finset (Finset ℕ)} {A : Finset ℕ} {k b i : ℕ} :
    A∈nearLexSlice X k b i ↔ A⊆Finset.range (k+b-i-1) ∧ A.card=k-i ∧ A∪highBlock (k+b) i∈X := by
  rw [nearLexSlice,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]

theorem nearLexSlice_shifted {X : Finset (Finset ℕ)} (hs : ShiftedFaces X) (k b i : ℕ) :
    ShiftedFaces (nearLexSlice X k b i) := by
  intro A hA x y hxy hy hx
  obtain ⟨hAr,hAc,hAX⟩ := mem_nearLexSlice.mp hA
  have hy' := Finset.mem_range.mp (hAr hy)
  have hx' := hxy.trans hy'
  have hyN : y∉highBlock (k+b) i := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_range.mpr (by omega))
  have hxN : x∉highBlock (k+b) i := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_range.mpr (by omega))
  apply mem_nearLexSlice.mpr
  refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hx',(Finset.erase_subset _ _).trans hAr⟩,?_,?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_erase.mp h).2),
      Finset.card_erase_add_one hy,hAc]
  · have H := hs _ hAX hxy (Finset.mem_union.mpr (Or.inl hy)) (by simp [hx,hxN])
    rwa [Finset.erase_union_distrib,Finset.erase_eq_of_notMem hyN,← Finset.insert_union] at H

theorem nearLexSlice_card_le (X : Finset (Finset ℕ)) (k b i : ℕ) :
    (nearLexSlice X k b i).card≤(k+b-i-1).choose (k-i) := by
  unfold nearLexSlice
  simpa only [Finset.card_powersetCard,Finset.card_range] using
    (Finset.card_filter_le _ _ : (((Finset.range (k+b-i-1)).powersetCard (k-i)).filter _).card ≤ _)

theorem nearLexSlice_cross {X Y : Finset (Finset ℕ)} (hsY : ShiftedFaces Y)
    (hCross : ∀ A∈X,∀ B∈Y,1≤(A∩B).card)
    {k b i j : ℕ} (hi : i≤k) (hj : j≤b)
    {A B : Finset ℕ} (hA : A∈nearLexSlice X k b i) (hB : B∈nearLexSlice Y b k j) :
    1≤(A∩B).card := by
  obtain ⟨hAr,hAc,hAX⟩ := mem_nearLexSlice.mp hA
  obtain ⟨hBr,hBc,hBY⟩ := mem_nearLexSlice.mp hB
  rw [Nat.add_comm b k] at hBr hBY
  exact nearLex_slices_cross hsY hCross hi hj hAr hBr hAc hBc hAX hBY

def nearRun (C : Finset ℕ) (m : ℕ) : ℕ := terminalSuccesses (faceWord C m)

theorem nearRun_projection_decode {C : Finset ℕ} {k b : ℕ}
    (hC : C.card=k) (hBox : C⊆Finset.range (k+b)) (hb : 0<b) :
    let i := nearRun C (k+b)
    let S := C∩Finset.range (k+b-i-1)
    i≤k ∧ S.card=k-i ∧ C=S∪highBlock (k+b) i ∧
      ∃ q, 0<q ∧ q≤k+b ∧ q-prefixCount C q=b ∧ q-1∉C ∧ i=k-prefixCount C q := by
  let i := nearRun C (k+b)
  obtain ⟨l,hlm,hl,hafter,hq⟩ := exists_faceWord_last_failure hC hBox hb
  have ht : i=k+b-(l+1) := by
    have H := faceWord_terminal_last_failure (d:=k+b-(l+1)) hl
    have E : l+1+(k+b-(l+1))=k+b := by omega
    rw [E] at H
    exact H hafter
  have hp := prefixCount_le_prefix_length C (l+1)
  have he : prefixCount C (l+1)=prefixCount C l := by
    rw [prefixCount_succ_exact,ite_eq_right hl,Nat.add_zero]
  have hidx : k+b-i-1=l := by omega
  have hQ : k+b-i=l+1 := by omega
  change i≤k ∧ (C∩Finset.range (k+b-i-1)).card=k-i ∧
    C=(C∩Finset.range (k+b-i-1))∪highBlock (k+b) i ∧ _
  refine ⟨by omega,?_,?_,l+1,by omega,by omega,hq,by simpa using hl,by omega⟩
  · rw [hidx,← show prefixCount C l=(C∩Finset.range l).card from rfl,← he]
    omega
  · rw [hidx,highBlock,hQ]
    have H : C∩Finset.range (l+1)=C∩Finset.range l := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_range]
      constructor
      · rintro ⟨hz,h⟩
        exact ⟨hz,lt_of_le_of_ne (by omega) (fun h => hl (h ▸ hz))⟩
      · exact fun ⟨h1,h2⟩ => ⟨h1,by omega⟩
    rw [← H]
    exact quota_fills_tail hC hBox (by omega) hq

/-- Count a family by its terminal run and initial slice. A near-depth
fibre costs a single coefficient, rather than a cumulative weight. -/
theorem nearLex_card_bound {P X : Finset (Finset ℕ)} {k b : ℕ}
    (hdown : DownwardFaces P) (hsP : ShiftedFaces P) (he : FacesExtendTo P (k+b-1))
    (hX : X⊆P) (hsX : ShiftedFaces X) (hr : ∀ A∈X,A.card=k) (hb : 0<b) :
    let H := shiftedNormalized P (k+b-1)
    (X.card : ℚ) ≤ ∑ i ∈ Finset.range (k+1),coeff i H*((nearLexSlice X k b i).card : ℚ) := by
  classical
  let H := shiftedNormalized P (k+b-1)
  let C (A : Finset ℕ) := cappedProjection A k b
  let r (A : Finset ℕ) := nearRun (C A) (k+b)
  let seed (i : ℕ) (A : Finset ℕ) := C A∩Finset.range (k+b-i-1)
  have hd (A : Finset ℕ) (hA : A∈X) := nearRun_projection_decode
    (cappedProjection_card (hr A hA) b) (cappedProjection_subset A k b) hb
  have hrX (A : Finset ℕ) (hA : A∈X) : r A∈Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hd A hA).1)
  have Hsum := Finset.sum_fiberwise_of_maps_to hrX (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at Hsum
  change (X.card : ℚ) ≤ _
  rw [← Hsum]
  apply Finset.sum_le_sum
  intro i hi
  let Xi := X.filter (fun A => r A=i)
  have hseed (A : Finset ℕ) (hA : A∈Xi) : seed i A ∈ nearLexSlice X k b i := by
    obtain ⟨hAX,hi⟩ := Finset.mem_filter.mp hA
    have dec := hd A hAX
    change r A=i at hi
    have hk : (seed i A).card=k-i := by rw [← hi]; exact dec.2.1
    have H : C A=seed i A∪highBlock (k+b) i := by rw [← hi]; exact dec.2.2.1
    have hCX : C A∈X := by
      have h : C A ∈ X.image (fun B => cappedProjection B k b) := Finset.mem_image.mpr ⟨A,hAX,rfl⟩
      rw [cappedProjection_image_eq_restriction hsX hr] at h
      exact (Finset.mem_filter.mp h).1
    exact mem_nearLexSlice.mpr ⟨Finset.inter_subset_right,hk,H ▸ hCX⟩
  have HH := Finset.sum_fiberwise_of_maps_to hseed (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at HH
  change (Xi.card : ℚ) ≤ coeff i H*((nearLexSlice X k b i).card : ℚ)
  rw [← HH,mul_comm (coeff i H),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro S hS
  let W := Xi.filter (fun A => seed i A=S)
  change (W.card : ℚ) ≤ coeff i H
  by_cases hn : W.Nonempty
  · obtain ⟨A,hA⟩ := hn
    obtain ⟨hAi,hseedA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAX,hiA⟩ := Finset.mem_filter.mp hAi
    obtain ⟨q,hq0,hqm,hq,hl,hrun⟩ := (hd A hAX).2.2.2
    have Hfib := projectionFiber_terminalWeight_one_short hdown hsP he
      (cappedProjection_card (hr A hAX) b) (cappedProjection_subset A k b) hq0 hqm hq hb hl
    change r A=k-prefixCount (C A) q at hrun
    rw [← hrun,hiA] at Hfib
    rw [← Hfib]
    exact_mod_cast Finset.card_le_card (show W ⊆ projectionFiber P k b (C A) from by
      intro B hB
      obtain ⟨hBi,hseedB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBX,hiB⟩ := Finset.mem_filter.mp hBi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hX hBX,hr B hBX⟩,?_⟩
      have HA : C A=S∪highBlock (k+b) i := by rw [← hseedA,← hiA]; exact (hd A hAX).2.2.1
      have HB : C B=S∪highBlock (k+b) i := by rw [← hseedB,← hiB]; exact (hd B hBX).2.2.1
      exact HB.trans HA.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
    exact shiftedNormalized_coeffNN hdown hsP he i

#print axioms nearLex_card_bound

end HTTrees
