module

public import HTTrees.ExteriorCoordinateRank
public import HTTrees.TriangularContractionRank

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def exteriorSplit (v : V) : E L V →ₗ[L] E L V × E L V :=
  (dropContaining L v).prod (coordinate L v)

theorem exteriorSplit_injective (v : V) : Function.Injective (exteriorSplit (L:=L) v) := by
  intro x y he
  have H1 := congrArg Prod.fst he
  have H2 := congrArg Prod.snd he
  change dropContaining L v x=dropContaining L v y at H1
  change coordinate L v x=coordinate L v y at H2
  rw [← coordinate_insert_decompose v x,← coordinate_insert_decompose v y,H1,H2]

theorem dropContaining_insertOperator (v : V) (x : E L V) :
    dropContaining L v (insertOperator L v x)=0 := by
  have E : (dropContaining L v).comp (insertOperator L v) = 0 := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,LinearMap.zero_apply,insertOperator_basis]
    split <;> simp
  exact DFunLike.congr_fun E x

theorem dropContaining_eq_of_coordinate_eq_zero (v : V) {x : E L V}
    (h : coordinate L v x=0) : dropContaining L v x=x := by
  simpa only [h,map_zero,add_zero] using coordinate_insert_decompose v x

/-- Deletion/insertion decomposition of a finite exterior family at one vertex. -/
noncomputable def splitAbsent (F : Finset (Finset V)) (v : V) : Submodule L (E L V) :=
  faceSpan (F.filter (v ∉ ·))

noncomputable def splitPresent (F : Finset (Finset V)) (v : V) : Submodule L (E L V) :=
  faceSpan (deletedFamily F v)

theorem coordinate_eq_zero_of_absent {F : Finset (Finset V)} {v : V} {x : E L V}
    (h : x∈splitAbsent F v) : coordinate L v x=0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    simp [(Finset.mem_filter.mp hs).2]
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

theorem coordinate_eq_zero_of_present {F : Finset (Finset V)} {v : V} {x : E L V}
    (h : x∈splitPresent F v) : coordinate L v x=0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

noncomputable def exteriorAssemble (F : Finset (Finset V)) (v : V) :
    splitAbsent (L:=L) F v × splitPresent (L:=L) F v →ₗ[L] E L V :=
  (splitAbsent F v).subtype.coprod ((insertOperator L v).comp (splitPresent F v).subtype)

theorem dropContaining_mem_splitAbsent (F : Finset (Finset V)) (v : V)
    {z : E L V} (hz : z∈faceSpan F) : dropContaining L v z ∈ splitAbsent F v := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,hs,rfl⟩ := hz
    rw [dropContaining_basis]
    split
    · exact Submodule.zero_mem _
    · rename_i h
      exact basis_mem_faceSpan (Finset.mem_filter.mpr ⟨hs,h⟩)
  | zero => simp
  | add z y _ _ hz hy => rw [map_add]; exact Submodule.add_mem _ hz hy
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

theorem splitAbsent_le_faceSpan (F : Finset (Finset V)) (v : V) :
    splitAbsent (L:=L) F v≤faceSpan F := by
  apply Submodule.span_mono
  rintro z ⟨s,hs,rfl⟩
  exact ⟨s,(Finset.mem_filter.mp hs).1,rfl⟩

theorem exteriorAssemble_range (F : Finset (Finset V)) (v : V) :
    (exteriorAssemble (L:=L) F v).range = faceSpan F := by
  have Hc : (faceSpan (K:=L) F).map (coordinate L v)=splitPresent (L:=L) F v :=
    coordinate_map_faceSpan F v
  apply le_antisymm
  · rintro w ⟨⟨x,y⟩,rfl⟩
    change x.val+insertOperator L v y.val ∈ faceSpan F
    apply Submodule.add_mem _ (splitAbsent_le_faceSpan F v x.property)
    have hy : y.val ∈ (faceSpan (K:=L) F).map (coordinate L v) :=
      Eq.mp (congrArg (fun S : Submodule L (E L V) => y.val∈S) Hc.symm) y.property
    obtain ⟨z,hz,hzy⟩ := Submodule.mem_map.mp hy
    rw [← hzy,eq_sub_of_add_eq' (coordinate_insert_decompose v z)]
    exact Submodule.sub_mem _ hz (splitAbsent_le_faceSpan F v (dropContaining_mem_splitAbsent F v hz))
  · intro z hz
    have H0 := dropContaining_mem_splitAbsent F v hz
    have H1 : coordinate L v z∈splitPresent (L:=L) F v := by
      rw [← Hc]
      exact Submodule.mem_map.mpr ⟨z,hz,rfl⟩
    have E : exteriorAssemble (L:=L) F v (⟨dropContaining L v z,H0⟩,⟨coordinate L v z,H1⟩)=z :=
      coordinate_insert_decompose v z
    exact LinearMap.mem_range.mpr ⟨_,E⟩

/-- After splitting input and output at v, contraction is triangular.
The sign in the second block is the exterior Leibniz sign. -/
theorem exterior_contraction_triangular (F : Finset (Finset V)) (v : V) (a : V → L) :
    (exteriorSplit v).comp ((contraction a).comp (exteriorAssemble F v)) =
      triangularContraction ((contraction a).domRestrict (splitAbsent F v))
        (a v • (splitPresent F v).subtype) (-((contraction a).domRestrict (splitPresent F v))) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have hx := coordinate_eq_zero_of_absent x.property
  have hy := coordinate_eq_zero_of_present y.property
  have Hx : coordinate L v (contraction a x.val)=0 := by rw [coordinate_anticomm_contraction,hx,map_zero,neg_zero]
  have Hy : coordinate L v (contraction a y.val)=0 := by rw [coordinate_anticomm_contraction,hy,map_zero,neg_zero]
  have E : coordinate L v (insertOperator L v (contraction a y.val))=contraction a y.val := by
    simpa only [Hy,map_zero,add_zero] using coordinate_insert v (contraction a y.val)
  change (dropContaining L v (contraction a (x.val+insertOperator L v y.val)),
    coordinate L v (contraction a (x.val+insertOperator L v y.val))) =
    (contraction a x.val+a v • y.val,-contraction a y.val)
  have HI : contraction a (insertOperator L v y.val)=a v • y.val-insertOperator L v (contraction a y.val) :=
    eq_sub_of_add_eq (contraction_insert a v y.val)
  rw [map_add,HI]
  congr 1 <;> simp [map_sub,map_smul,Hx,hy,E,dropContaining_eq_of_coordinate_eq_zero v Hx,
    dropContaining_eq_of_coordinate_eq_zero v hy,dropContaining_insertOperator]

#print axioms exteriorAssemble_range
#print axioms exterior_contraction_triangular

end HTTrees.Exterior
