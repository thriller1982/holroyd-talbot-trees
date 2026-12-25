module

public import HTTrees.LeafFamilyCompression
public import HTTrees.ExteriorShear
public import HTTrees.ExteriorTransitionFirstLarge

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

omit [CharZero L] in
theorem leafStable_shear_mem {F : Finset (Finset V)} {p y : V}
    (hF : LeafStable F p y) (c : L) {u : E L V} (hu : u∈faceSpan F) :
    shearExterior c y p u∈faceSpan F := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨A,hA,rfl⟩ := hu
    change faceBasis A + c • insertOperator L y (coordinate L p (faceBasis A))∈faceSpan F
    apply Submodule.add_mem _ (basis_mem_faceSpan hA)
    apply Submodule.smul_mem
    by_cases hp : p∈A
    · rw [coordinate_basis,ite_eq_left hp,map_smul,insertOperator_basis]
      by_cases hy : y∈A.erase p
      · rw [ite_eq_left hy,smul_zero]
        exact Submodule.zero_mem _
      · rw [ite_eq_right hy]
        apply Submodule.smul_mem
        apply Submodule.smul_mem
        apply basis_mem_faceSpan
        by_cases he : y=p
        · simpa only [he,Finset.insert_erase hp] using (show A∈F from hA)
        · have yn : y∉A := fun h => hy (Finset.mem_erase.mpr ⟨he,h⟩)
          exact hF A hA ⟨hp,yn⟩
    · rw [coordinate_basis,ite_eq_right hp,map_zero]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [CharZero L] in
private theorem coordinate_insertOperator_other {p y : V} (h : y≠p) (u : E L V) :
    coordinate L p (insertOperator L y u)= -insertOperator L y (coordinate L p u) := by
  rw [insertOperator_eq_generator_mul,insertOperator_eq_generator_mul]
  change contraction (fun x : V => if x=p then 1 else 0) (generator L y*u) = _
  rw [contraction_mul_generator,ite_eq_right h,zero_smul,zero_sub]
  rfl

theorem shearExterior_inv_apply {p y : V} (h : y≠p) (c : L) (u : E L V) :
    shearExterior (-c) y p (shearExterior c y p u)=u := by
  change u+c • insertOperator L y (coordinate L p u) +
    (-c) • insertOperator L y (coordinate L p (u+c • insertOperator L y (coordinate L p u)))=u
  rw [map_add,map_smul,coordinate_insertOperator_other h]
  have HH : coordinate L p (coordinate L p u)=0 := contraction_sq_eq_zero _ _
  rw [HH,map_zero,neg_zero,smul_zero,add_zero,neg_smul]
  abel

theorem shearExterior_injective {p y : V} (h : y≠p) (c : L) :
    Function.Injective (shearExterior c y p) := fun x z H => by
  have E := congrArg (shearExterior (-c) y p) H
  rwa [shearExterior_inv_apply h,shearExterior_inv_apply h] at E

theorem leafStable_shear_map_eq {F : Finset (Finset V)} {p y : V} (h : y≠p)
    (hF : LeafStable F p y) (c : L) :
    (faceSpan (K:=L) F).map (shearExterior c y p)=faceSpan F := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    exact leafStable_shear_mem hF c hu
  · intro x hx
    exact Submodule.mem_map.mpr ⟨shearExterior (-c) y p x,leafStable_shear_mem hF (-c) hx,
      by simpa only [neg_neg] using shearExterior_inv_apply h (-c) x⟩

omit [CharZero L] in
theorem pullCovector_vertexShear (a : V → L) (c : L) (y p : V) :
    pullCovector a (vertexShear c y p)=fun x => a x+if x=p then c*a y else 0 := by
  funext x
  by_cases hx : x=p
  · subst x
    simp [pullCovector,vertexShear,LinearMap.smulRight_apply,smul_eq_mul]
    rw [← Finsupp.smul_single_one, map_smul,evalCovector_single_one]
    rfl
  · simp [pullCovector,vertexShear,LinearMap.smulRight_apply,hx]

theorem leafStable_contraction_rank_after_shear [Fintype V] {F : Finset (Finset V)}
    {p y : V} (h : y≠p) (hF : LeafStable F p y) (a : V → L) (c : L) :
    Module.finrank L ↥((faceSpan F).map (contraction a)) =
      Module.finrank L ↥((faceSpan F).map (contraction (fun x => a x+if x=p then c*a y else 0))) := by
  let U := faceSpan (K:=L) F
  let b := fun x => a x+if x=p then c*a y else 0
  let σ := shearExterior c y p
  have E : (contraction a).comp σ = σ.comp (contraction b) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,σ]
    rw [← exterior_map_vertexShear,contraction_map,pullCovector_vertexShear,exterior_map_vertexShear]
  change Module.finrank L ↥(U.map (contraction a))=Module.finrank L ↥(U.map (contraction b))
  calc
    _ = Module.finrank L ↥((U.map σ).map (contraction a)) := by rw [leafStable_shear_map_eq h hF]
    _ = Module.finrank L ↥((U.map (contraction b)).map σ) := by rw [← Submodule.map_comp,E,Submodule.map_comp]
    _ = _ := by
      rw [← LinearMap.range_domRestrict]
      exact (LinearEquiv.ofInjective (σ.domRestrict (U.map (contraction b)))
        ((shearExterior_injective h c).comp Subtype.val_injective)).finrank_eq.symm

theorem forestFaces_leafStable {G : SimpleGraph V} {D : Finset V} {p y : V}
    (hy : y∈D) (hLeaf : ∀ x,G.Adj y x → x=p) (r : ℕ) :
    LeafStable (degreeFaces G D r) p y := by
  intro A hA h
  obtain ⟨hsub,hI,hr⟩ := mem_degreeFaces.mp hA
  exact mem_degreeFaces.mpr ⟨Finset.insert_subset_iff.mpr ⟨hy,(Finset.erase_subset _ _).trans hsub⟩,
    leafReplace_independent hLeaf hI,(leafReplace_card h).trans hr⟩

section Support

variable {W : Type} [LinearOrder W] [Fintype W]

theorem leafStable_add_support_rank {F : Finset (Finset W)} {C : Finset W} {p y : W}
    (hy : y∈C) (hp : p∉C) (hF : LeafStable F p y) :
    familyContractionRank F (supportCovector (insert p C)) =
      familyContractionRank F (supportCovector C) := by
  have H : y≠p := fun h => hp (h ▸ hy)
  have E := leafStable_contraction_rank_after_shear H hF (supportCovector (L:=ℚ) C) 1
  have E' : supportCovector (L:=ℚ) C y=1 := by simp [supportCovector,hy]
  rw [E',one_mul] at E
  unfold familyContractionRank
  rw [supportCovector_insert hp]
  exact E.symm

theorem leaf_add_support_imageSeries {G : SimpleGraph W} {D C : Finset W} {p y : W}
    (hyD : y∈D) (hyC : y∈C) (hp : p∉C) (hLeaf : ∀ x,G.Adj y x → x=p) :
    imageSeries G D (supportCovector (L:=CovectorField W) (insert p C)) =
      imageSeries G D (supportCovector (L:=CovectorField W) C) := by
  ext i
  rw [imageSeries,imageSeries,coeff_mk,coeff_mk]
  let L := CovectorField W
  have H : y≠p := fun h => hp (h ▸ hyC)
  have E := leafStable_contraction_rank_after_shear
    H (forestFaces_leafStable hyD hLeaf (i+1)) (supportCovector (L:=L) C) 1
  rw [supportCovector_insert hp]
  have HE : (fun x => supportCovector (L:=L) C x + if x=p then 1*supportCovector (L:=L) C y else 0)=
      (fun x => supportCovector (L:=L) C x + if x=p then 1 else 0) := by
    funext x
    rw [show supportCovector (L:=L) C y=1 by simp [supportCovector,hyC],mul_one]
  rw [HE] at E
  exact_mod_cast E.symm

theorem leaf_add_support_threshold {G : SimpleGraph W} {D C : Finset W} {p y : W}
    (hyD : y∈D) (hyC : y∈C) (hp : p∉C) (hLeaf : ∀ x,G.Adj y x → x=p) (k : ℕ) :
    forestThreshold G D (insert p C) k=forestThreshold G D C k := by
  unfold forestThreshold
  rw [leaf_add_support_imageSeries hyD hyC hp hLeaf]

theorem leaf_add_support_not_first_large {G : SimpleGraph W} {D C : Finset W} {F : Finset (Finset W)}
    {p y : W} (hyD : y∈D) (hyC : y∈C) (hp : p∉C) (hLeaf : ∀ x,G.Adj y x → x=p)
    (hF : LeafStable F p y) (k : ℕ) (e : ℚ)
    (hle : (familyContractionRank F (supportCovector C) : ℚ) ≤ forestThreshold G D C k+e) :
    (familyContractionRank F (supportCovector (insert p C)) : ℚ) ≤ forestThreshold G D (insert p C) k+e := by
  rw [leafStable_add_support_rank hyC hp hF,leaf_add_support_threshold hyD hyC hp hLeaf]
  exact hle

end Support

#print axioms leafStable_contraction_rank_after_shear
#print axioms forestFaces_leafStable
#print axioms leaf_add_support_not_first_large

end HTTrees.Exterior
