module

public import HTTrees.ExteriorLeibniz
public import HTTrees.ExteriorRank

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

def WedgeZero (U W : Submodule L (E L V)) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, u * w = 0

def Homogeneous (r : ℕ) (U : Submodule L (E L V)) : Prop :=
  ∀ (a : V → L) (u : E L V), u ∈ U → ∀ w : E L V,
    contraction a (u*w) = contraction a u * w + ((-1 : L)^r) • (u * contraction a w)

theorem homogeneous_mono {r : ℕ} {S T : Submodule L (E L V)}
    (h : Homogeneous r T) (hle : S ≤ T) : Homogeneous r S :=
  fun a u hu w => h a u (hle hu) w

theorem degreeSpace_homogeneous (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    Homogeneous r (degreeSpace G D r : Submodule L (E L V)) :=
  fun a _ hu w => contraction_mul_homogeneous a _ r
    (fun _ hs => (mem_degreeFaces.mp hs).2.2) hu w

omit [LinearOrder V] in
theorem wedgeZero_mono {S T U W : Submodule L (E L V)}
    (h : WedgeZero U W) (hs : S ≤ U) (ht : T ≤ W) : WedgeZero S T :=
  fun u hu w hw => h u (hs hu) w (ht hw)

theorem wedgeZero_contraction_left {U W : Submodule L (E L V)} {r : ℕ}
    (hu : Homogeneous r U) (huw : WedgeZero U W) (a : V → L) :
    WedgeZero (U.map (contraction a)) (CycleSpace (contraction a) W) := by
  intro u hu' w hw
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hu'
  obtain ⟨hw,hzw⟩ := mem_cycleSpace.mp hw
  have H := hu a v hv w
  rw [huw v hv w hw,hzw,map_zero,mul_zero,smul_zero,add_zero] at H
  exact H.symm

theorem wedgeZero_contraction_right {U W : Submodule L (E L V)} {r : ℕ}
    (hu : Homogeneous r U) (huw : WedgeZero U W) (a : V → L) :
    WedgeZero (CycleSpace (contraction a) U) (W.map (contraction a)) := by
  intro u hu' w hw
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨hu',hzu⟩ := mem_cycleSpace.mp hu'
  have H := hu a u hu' v
  rw [huw u hu' v hv,hzu,map_zero,zero_mul,zero_add] at H
  exact (smul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem contraction_map_degree_le (G : SimpleGraph V) (D : Finset V)
    (a : V → L) (k : ℕ) :
    (degreeSpace G D (k+1) : Submodule L (E L V)).map (contraction a) ≤ degreeSpace G D k :=
  Submodule.map_le_iff_le_comap.mpr fun _ hw => contraction_mem_degreeSpace G D a k hw

/-- All five wedge-zero assertions in the cross-intersection part of §1. -/
theorem contracted_parts_wedgeZero (G : SimpleGraph V) (D : Finset V) (k : ℕ)
    (U : Submodule L (E L V)) (hU : U ≤ degreeSpace G D (k+2))
    (hUU : WedgeZero U U) (a b : V → L) :
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let X₁ := X.map (contraction b)
    let X₀ := CycleSpace (contraction b) X
    let W₁ := W.map (contraction b)
    let W₀ := CycleSpace (contraction b) W
    WedgeZero X W ∧ WedgeZero W W ∧ WedgeZero X₁ W₀ ∧ WedgeZero X₀ W₁ ∧ WedgeZero W₁ W₀ := by
  dsimp only
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  have hxD : X ≤ degreeSpace G D (k+1) :=
    (Submodule.map_mono hU).trans (contraction_map_degree_le G D a (k+1))
  have hXW : WedgeZero X W :=
    wedgeZero_contraction_left (homogeneous_mono (degreeSpace_homogeneous G D _) hU) hUU a
  have hWW : WedgeZero W W := wedgeZero_mono hUU inf_le_left inf_le_left
  have hhX : Homogeneous (k+1) X := homogeneous_mono (degreeSpace_homogeneous G D _) hxD
  have hhW : Homogeneous (k+2) W :=
    homogeneous_mono (degreeSpace_homogeneous G D _) (inf_le_left.trans hU)
  exact ⟨hXW,hWW,wedgeZero_contraction_left hhX hXW b,
    wedgeZero_contraction_right hhX hXW b,wedgeZero_contraction_left hhW hWW b⟩

theorem faceSpan_wedgeZero_of_intersecting (F : Finset (Finset V)) {r : ℕ}
    (hr : 0 < r) (hunif : ∀ s ∈ F, s.card = r) (hF : Intersecting F) :
    WedgeZero (faceSpan F : Submodule L (E L V)) (faceSpan F) := by
  intro u hu w hw
  apply faceSpan_mul_eq_zero _ hu hw
  intro s hs t ht
  exact Finset.not_disjoint_iff.mpr (intersecting_meet hr hunif hF hs ht)

#print axioms contracted_parts_wedgeZero

end HTTrees.Exterior
