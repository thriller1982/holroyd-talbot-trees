module

public import HTTrees.TreeJ7RankPencil
public import HTTrees.TreeJ7OrdinaryEndpoint
public import HTTrees.TreeJ7ExceptionalEndpoint

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A finite collection of nonvanishing linear tests can be imposed
without decreasing the contraction rank, by following a good direction. -/
theorem contraction_perturb_beyond_tests {I : Type*} [Fintype I] (U : Submodule ℚ (E ℚ V))
    (test : I→((V→ℚ)→ₗ[ℚ]ℚ)) (b c : V→ℚ) (hc : ∀ i, test i c≠0) :
    ∃ b' : V→ℚ, (∀ i,test i b'≠0) ∧
      Module.finrank ℚ (U.map (contraction b))≤Module.finrank ℚ (U.map (contraction b')) := by
  classical
  letI : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis faceBasis
  let F := (contraction b).domRestrict U
  let G := (contraction c).domRestrict U
  obtain ⟨B,hB⟩ := rank_pencil_finite_exceptions F G
  let C := (Finset.univ : Finset I).image (fun i=>-(test i b)/test i c)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (B∪C)
  have htB : t∉B := fun h=>ht (Finset.mem_union_left _ h)
  refine ⟨b+t • c,?_,?_⟩
  · intro i e
    have H : test i b+t*test i c=0 := by simpa only [map_add,map_smul,smul_eq_mul] using e
    have D : t=-(test i b)/test i c := (eq_div_iff (hc i)).mpr (by linarith only [H])
    exact ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,D.symm⟩))
  · have H := hB t htB
    have eq : F+t • G=(contraction (b+t • c)).domRestrict U := by
      change _=(contractionLinear (K:=ℚ) (V:=V) (b+t • c)).domRestrict U
      rw [map_add,map_smul]
      rfl
    rw [eq] at H
    change Module.finrank ℚ (LinearMap.range ((contraction b).domRestrict U))≤
      Module.finrank ℚ (LinearMap.range ((contraction (b+t • c)).domRestrict U)) at H
    rwa [LinearMap.range_domRestrict U (contraction b),LinearMap.range_domRestrict U (contraction (b+t • c))] at H

def covectorEntry (v : V) : (V→ℚ)→ₗ[ℚ]ℚ := LinearMap.proj v

def covectorMinor (a : V→ℚ) (u v : V) : (V→ℚ)→ₗ[ℚ]ℚ :=
  a u • covectorEntry v-a v • covectorEntry u

@[simp] theorem covectorEntry_apply (v : V) (b : V→ℚ) : covectorEntry v b=b v := rfl
@[simp] theorem covectorMinor_apply (a b : V→ℚ) (u v : V) : covectorMinor a u v b=minor a b u v := rfl

#print axioms contraction_perturb_beyond_tests

end HTTrees.Exterior
