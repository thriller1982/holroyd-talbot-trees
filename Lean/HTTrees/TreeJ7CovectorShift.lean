module

public import HTTrees.TreeJ7PathCoordinates

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type*} [LinearOrder V]

/-- Subtracting a multiple of the first covector does not change the
second image; this permits omitting one nonzero first coordinate
from the second path. -/
theorem second_image_covector_shift (U : Submodule ℚ (E ℚ V)) (a b : V→ℚ) (t : ℚ) :
    (U.map (contraction a)).map (contraction (b-t • a))=
      (U.map (contraction a)).map (contraction b) := by
  let S := U.map (contraction a)
  have E (w : E ℚ V) (hw : w∈S) : contraction (b-t • a) w=contraction b w := by
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    have H := map_sub (contractionLinear (K:=ℚ) (V:=V)) b (t • a)
    change contraction (b-t • a)=contraction b-contraction (t • a) at H
    rw [H,show contraction (t • a)=t • contraction a from map_smul
      (contractionLinear (K:=ℚ) (V:=V)) t a,LinearMap.sub_apply,LinearMap.smul_apply,
      contraction_sq_eq_zero,smul_zero,sub_zero]
  ext w
  simp only [Submodule.mem_map]
  exact ⟨fun ⟨z,hz,hw⟩=>⟨z,hz,(E z hz).symm.trans hw⟩,fun ⟨z,hz,hw⟩=>⟨z,hz,(E z hz).trans hw⟩⟩

theorem second_image_omit_coordinate (U : Submodule ℚ (E ℚ V)) (a b : V→ℚ)
    (v : V) (hv : a v≠0) :
    ∃ b' : V→ℚ, b' v=0 ∧
      (∀ w, a w=0 → b' w=b w) ∧
      (U.map (contraction a)).map (contraction b')=(U.map (contraction a)).map (contraction b) := by
  refine ⟨b-(b v/a v) • a,?_,?_,second_image_covector_shift U a b _⟩
  · simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hv]
  · intro w hw
    simp [Pi.sub_apply,Pi.smul_apply,hw]

#print axioms second_image_omit_coordinate

end HTTrees.Exterior
