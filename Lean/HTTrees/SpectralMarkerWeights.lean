module

public import HTTrees.SpectralMarkerMass
public import HTTrees.ShiftedQuotaWeights
public import HTTrees.WeightedProjection

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

def markerMultiplicity (P : Finset (Finset ℕ)) (m j : ℕ) :=
  ((prefixMarkers P m).filter (fun B=>B.card=j)).card

theorem markerMultiplicity_eq_coeff {P : Finset (Finset ℕ)} {m j : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P m) (hj : j < m) :
    (markerMultiplicity P m j:ℚ)=coeff j (shiftedNormalized P m) := by
  have H := shifted_scaled_series P m hd hs he (1-X) ratio (by
    rw [mul_add,mul_one,q_mul_ratio,sub_add_cancel])
  rw [q_mul_ratio] at H
  rw [shiftedNormalized,H,map_add,map_sum,map_sum]
  have Z (A : Finset ℕ) : coeff j ((X:ℚ⟦X⟧)^m*ratio^(A.card-m))=0 := by
    rw [coeff_X_pow_mul',ite_eq_right (not_le_of_gt hj)]
  simp only [Z,Finset.sum_const_zero,add_zero,coeff_X_pow]
  unfold markerMultiplicity
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have E : ((prefixMarkers P m).filter fun B=>j=B.card) =
      (prefixMarkers P m).filter (fun B=>B.card=j) := by
    ext B
    simp [eq_comm]
  rw [E]

def spectralBaseWeight (P : Finset (Finset ℕ)) (q s j : ℕ) : ℚ :=
  (markerMultiplicity P (2*s) j:ℚ)*((2*s-j).choose (q-j):ℚ)

theorem spectral_count_by_density {P X : Finset (Finset ℕ)} {s q : ℕ} (hq : q  ≤  2*s)
    (hP₁ : DownwardFaces P) (hP₂ : ShiftedFaces P) (hP₃ : FacesExtendTo P (2*s))
    (hX₁ : X⊆P) (hX₂ : ShiftedFaces X) (hX₃ : ∀ C∈X,C.card=q) :
    (X.card:ℚ)  ≤  ∑ j∈Finset.range (q+1), spectralBaseWeight P q s j*spectralDensity X q s j := by
  have H := spectral_marker_count_bound hq hP₁ hP₂ hP₃ hX₁ hX₂ hX₃
  have FL : ∑ B∈prefixMarkers P (2*s), (if B.card  ≤  q then (spectralProjection X q s B.card).card else 0) =
      ∑ B∈(prefixMarkers P (2*s)).filter (·.card  ≤  q), (spectralProjection X q s B.card).card := by
    rw [Finset.sum_filter]
  rw [FL] at H
  have HM : ∀ B∈(prefixMarkers P (2*s)).filter (·.card  ≤  q), B.card∈Finset.range (q+1) :=
    fun B hB=>Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hB).2; omega)
  rw [← Finset.sum_fiberwise_of_maps_to HM (fun B => (spectralProjection X q s B.card).card)] at H
  have HB (j : ℕ) (hj : j∈Finset.range (q+1)) :
      (∑ B∈((prefixMarkers P (2*s)).filter (·.card  ≤  q)).filter (·.card=j),
        (spectralProjection X q s B.card).card) =
      markerMultiplicity P (2*s) j * (spectralProjection X q s j).card := by
    have hc : j ≤ q := by have := Finset.mem_range.mp hj; omega
    have eq : ((prefixMarkers P (2*s)).filter (·.card  ≤  q)).filter (·.card=j)=
        (prefixMarkers P (2*s)).filter (·.card=j) := by
      ext B
      simp only [Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hc⟩,h.2⟩⟩
    rw [eq,Finset.sum_congr rfl fun B hB=>by rw [(Finset.mem_filter.mp hB).2]]
    simp [markerMultiplicity]
  rw [Finset.sum_congr rfl HB] at H
  have E (j : ℕ) (hj : j∈Finset.range (q+1)) : spectralBaseWeight P q s j*spectralDensity X q s j
      = ((markerMultiplicity P (2*s) j*(spectralProjection X q s j).card:ℕ):ℚ) := by
    have J := Finset.mem_range.mp hj
    have D : ((2*s-j).choose (q-j):ℚ)≠0 := by exact_mod_cast (Nat.choose_pos (show q-j ≤ 2*s-j by omega)).ne'
    unfold spectralBaseWeight spectralDensity
    push_cast
    field_simp
  rw [Finset.sum_congr rfl E,← Nat.cast_sum]
  exact_mod_cast H

theorem spectralBaseWeight_sum {P : Finset (Finset ℕ)} {s q : ℕ} (hq : q < 2*s)
    (hP₁ : DownwardFaces P) (hP₂ : ShiftedFaces P) (hP₃ : FacesExtendTo P (2*s)) :
    ∑ j∈Finset.range (q+1), spectralBaseWeight P q s j = phi q (2*s) (shiftedNormalized P (2*s)) := by
  unfold phi
  apply Finset.sum_congr rfl
  intro j hj
  rw [spectralBaseWeight,markerMultiplicity_eq_coeff hP₁ hP₂ hP₃
    (by have := Finset.mem_range.mp hj; omega)]

#print axioms spectral_count_by_density
#print axioms spectralBaseWeight_sum
end HTTrees
