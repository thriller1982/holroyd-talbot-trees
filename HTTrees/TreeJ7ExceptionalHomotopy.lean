module

public import HTTrees.ExteriorPairCover
public import HTTrees.ExteriorProjection

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V K : Type*} [LinearOrder V] [Field K]

theorem contraction_dropContaining_commute (a : V→K) (p : V) (hp : a p=0) (w : E K V) :
    contraction a (dropContaining K p w)=dropContaining K p (contraction a w) := by
  have E (u : E K V) : dropContaining K p u=u-insertOperator K p (coordinate K p u) :=
    eq_sub_of_add_eq (coordinate_insert_decompose p u)
  rw [E w,E (contraction a w),map_sub]
  have H := contraction_insert a p (coordinate K p w)
  rw [hp,zero_smul] at H
  have E' : contraction a (insertOperator K p (coordinate K p w)) =
      -(insertOperator K p (contraction a (coordinate K p w))) := eq_neg_of_add_eq_zero_left H
  rw [E',coordinate_anticomm_contraction,map_neg]

theorem forest_dropContaining_mem_erase (G : SimpleGraph V) (D : Finset V) (p : V)
    {w : E K V} (hw : w∈forestSpan G D) :
    dropContaining K p w∈forestSpan G (D.erase p) := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [dropContaining_basis]
    split
    · exact Submodule.zero_mem _
    · rename_i hps
      obtain ⟨hsD,hsI⟩ := mem_independentFaces.mp hs
      exact basis_mem_faceSpan (mem_independentFaces.mpr
        ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun e=>hps (e ▸ hx),hsD hx⟩,hsI⟩)
  | zero => simp
  | add z y _ _ hz hy => exact map_add (dropContaining K p) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (dropContaining K p) c z ▸ Submodule.smul_mem _ c hz

theorem forest_remainder_mem_erase_of_adj (G : SimpleGraph V) (D : Finset V)
    {p q : V} (h : G.Adj p q) {w : E K V} (hw : w∈forestSpan G D) :
    w-dropContaining K p w∈forestSpan G (D.erase q) := by
  let L : E K V →ₗ[K] E K V := LinearMap.id-dropContaining K p
  change L w∈_
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    change faceBasis s-dropContaining K p (faceBasis s)∈_
    rw [dropContaining_basis]
    split
    · rename_i hps
      rw [sub_zero]
      obtain ⟨hsD,hsI⟩ := mem_independentFaces.mp hs
      have hqs : q∉s := fun hq=>hsI hps hq h.ne h
      exact basis_mem_faceSpan (mem_independentFaces.mpr
        ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun e=>hqs (e ▸ hx),hsD hx⟩,hsI⟩)
    · rw [sub_self]
      exact Submodule.zero_mem _
  | zero => simp
  | add z y _ _ hz hy => exact map_add L z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul L c z ▸ Submodule.smul_mem _ c hz

/-- On the exceptional branch a protected second pair contracts both
the first image and the first kernel, even if the first differential
has nonzero homology. The projection is by presence of a support
vertex on which both differentials vanish. -/
theorem j7_exceptional_second_exact {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (edge : SupportEdge G D p q x y) (a b : V→K)
    (ap : a p=0) (bp : b p=0) (ax : a x=0) (ay : a y=0) (bx : b x≠0) (byy : b y≠0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) ∧
    ExactOn (contraction b) ((forestSpan G D).map (contraction a)) := by
  let P := dropContaining K p
  let R : E K V→ₗ[K] E K V := LinearMap.id-P
  let H : E K V→ₗ[K] E K V := (b x)⁻¹ • (insertOperator K x).comp P +
    (b y)⁻¹ • (insertOperator K y).comp R
  have mono {D' : Finset V} (h : D'⊆D) : (forestSpan G D' : Submodule K (E K V))≤forestSpan G D := by
    apply Submodule.span_mono
    rintro z ⟨s,hs,rfl⟩
    obtain ⟨hsD,hsI⟩ := mem_independentFaces.mp hs
    exact ⟨s,mem_independentFaces.mpr ⟨hsD.trans h,hsI⟩,rfl⟩
  have Hmem (z : E K V) (hz : z∈forestSpan G D) : H z∈forestSpan G D := by
    have X := insertOperator_mem_of_isolated G (D.erase p) edge.isolated₁.1 edge.isolated₁.2
      (forest_dropContaining_mem_erase G D p hz)
    have Y := insertOperator_mem_of_isolated G (D.erase q) edge.isolated₂.1 edge.isolated₂.2
      (forest_remainder_mem_erase_of_adj G D edge.adj hz)
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (mono (Finset.erase_subset _ _) X))
      (Submodule.smul_mem _ _ (mono (Finset.erase_subset _ _) Y))
  have Hom (c : V→K) (hc : c p=0) (z : E K V) :
      contraction c (H z)+H (contraction c z) =
        ((b x)⁻¹*c x) • P z+((b y)⁻¹*c y) • R z := by
    have hp := contraction_dropContaining_commute c p hc z
    change contraction c (P z)=P (contraction c z) at hp
    have hr : contraction c (R z)=R (contraction c z) := by simp only [R,LinearMap.sub_apply,
      LinearMap.id_apply,map_sub,hp]
    calc
      _ = (b x)⁻¹ • (contraction c (insertOperator K x (P z))+
          insertOperator K x (contraction c (P z))) +
          (b y)⁻¹ • (contraction c (insertOperator K y (R z))+
          insertOperator K y (contraction c (R z))) := by
        simp only [H,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_add,map_smul,smul_add,hp,hr]
        abel
      _ = _ := by rw [contraction_insert,contraction_insert,smul_smul,smul_smul]
  have Ha (z : E K V) : contraction a (H z)+H (contraction a z)=0 := by
    simpa only [ax,ay,mul_zero,zero_smul,add_zero] using Hom a ap z
  have Hb (z : E K V) : contraction b (H z)+H (contraction b z)=z := by
    have E := Hom b bp z
    rw [inv_mul_cancel₀ bx,inv_mul_cancel₀ byy,one_smul,one_smul] at E
    rw [E]
    change P z+(z-P z)=z
    abel
  have hab (z : E K V) : H (contraction a z)=-(contraction a (H z)) :=
    eq_neg_of_add_eq_zero_right (Ha z)
  constructor
  · intro w hw hbw
    obtain ⟨hF,hA⟩ := mem_cycleSpace.mp hw
    refine ⟨H w,mem_cycleSpace.mpr ⟨Hmem w hF,?_⟩,?_⟩
    · simpa only [hA,map_zero,add_zero] using Ha w
    · simpa only [hbw,map_zero,add_zero] using Hb w
  · intro w hw hbw
    refine ⟨H w,?_,?_⟩
    · obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
      rw [hab]
      exact Submodule.neg_mem _ (Submodule.mem_map.mpr ⟨_,Hmem z hz,rfl⟩)
    · simpa only [hbw,map_zero,add_zero] using Hb w

#print axioms j7_exceptional_second_exact

end HTTrees.Exterior
