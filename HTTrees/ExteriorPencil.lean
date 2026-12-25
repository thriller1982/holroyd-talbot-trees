module

public import HTTrees.ExteriorHomology

@[expose] public section

namespace HTTrees.ExactCover

open HTTrees.Exterior

variable {K M : Type*} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M]

/-- A lifting version of the pencil argument. The maps from the
lift space factor through its projection onto the domain homology. -/
theorem subsingleton_of_lifted_pencil
    {W H J : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [AddCommGroup J] [Module K J]
    (p : W →ₗ[K] H) (q : W →ₗ[K] J) (e : H ≃ₗ[K] J)
    (hp : Function.Surjective p) (hker : LinearMap.ker p ≤ LinearMap.ker q)
    (honto : ∀ c : K, Function.Surjective (q + c • e.toLinearMap.comp p)) :
    Subsingleton H := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have he (w : W) : p (s (p w)) = p w := by
    exact LinearMap.congr_fun hs (p w)
  have hq (w : W) : q (s (p w)) = q w := by
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    apply LinearMap.mem_ker.mp (hker _)
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  apply subsingleton_of_surjective_pencil (q.comp s) e
  intro c y
  obtain ⟨w,hw⟩ := honto c y
  refine ⟨p w,?_⟩
  change q (s (p w)) + c • e (p w) = y
  rw [hq]
  exact hw

/-- The subspaces used in adjacent degrees of the contraction pencil. -/
abbrev FirstKernel (a : M →ₗ[K] M) (S : Submodule K M) :=
  CycleSpace a S

abbrev FirstImage (a : M →ₗ[K] M) (T : Submodule K M) :=
  T.map a

/-- Vanishing of quotient homology in two successive degrees, stated
without choosing a model of quotient differentials. -/
def QuotientExactAt (b : M →ₗ[K] M) (S T B C : Submodule K M) : Prop :=
  ∀ x ∈ S, b x ∈ B → ∃ y ∈ T, x - b y ∈ C

omit [IsAlgClosed K] in
theorem image_le_kernel {a : M →ₗ[K] M} {S T : Submodule K M}
    (h : ∀ w ∈ T, a w ∈ S) (haa : ∀ w, a (a w) = 0) :
    FirstImage a T ≤ FirstKernel a S := by
  rintro x ⟨w,hw,rfl⟩
  exact mem_cycleSpace.mpr ⟨h w hw,haa w⟩

/-- Vanishing of homology on the kernel/image quotient in adjacent
degrees identifies their b-homology by the inclusion map. -/
noncomputable def kernelImageHomologyEquiv (a b : M →ₗ[K] M) (S T U : Submodule K M)
    (haST : ∀ w ∈ T, a w ∈ S) (haTU : ∀ w ∈ U, a w ∈ T)
    (haa : ∀ w, a (a w) = 0) (hbb : ∀ w, b (b w) = 0)
    {B : Submodule K M}
    (h0 : QuotientExactAt b (FirstKernel a S) (FirstKernel a T) B (FirstImage a T))
    (h1 : QuotientExactAt b (FirstKernel a T) (FirstKernel a U)
      (FirstImage a T) (FirstImage a U)) :
    HomologyAt b (FirstImage a T) (FirstImage a U) ≃ₗ[K]
      HomologyAt b (FirstKernel a S) (FirstKernel a T) := by
  apply inclusionHomologyEquiv b (image_le_kernel haST haa) (image_le_kernel haTU haa)
  · intro x hx hh
    obtain ⟨y,hy,rfl⟩ := hh
    obtain ⟨z,hz,hzy⟩ := h1 y hy (mem_cycleSpace.mp hx).1
    refine ⟨y - b z,hzy,?_⟩
    simp [hbb z]
  · intro x hx
    obtain ⟨hx,hbx⟩ := mem_cycleSpace.mp hx
    obtain ⟨y,hy,hxy⟩ := h0 x hx (by simp [hbx])
    refine ⟨x - b y,mem_cycleSpace.mpr ⟨hxy,by simp [hbx,hbb y]⟩,y,hy,?_⟩
    abel

theorem kernelImageHomologyEquiv_apply (a b : M →ₗ[K] M) (S T U : Submodule K M)
    (haST : ∀ w ∈ T, a w ∈ S) (haTU : ∀ w ∈ U, a w ∈ T)
    (haa : ∀ w, a (a w) = 0) (hbb : ∀ w, b (b w) = 0)
    {B : Submodule K M}
    (h0 : QuotientExactAt b (FirstKernel a S) (FirstKernel a T) B (FirstImage a T))
    (h1 : QuotientExactAt b (FirstKernel a T) (FirstKernel a U)
      (FirstImage a T) (FirstImage a U))
    (x : CycleSpace b (FirstImage a T)) :
    kernelImageHomologyEquiv a b S T U haST haTU haa hbb h0 h1
      ((Boundaries b (FirstImage a T) (FirstImage a U)).mkQ x) =
    (Boundaries b (FirstKernel a S) (FirstKernel a T)).mkQ
      (Submodule.inclusion (inf_le_inf_right _ (image_le_kernel haST haa)) x) := rfl

/-- Graded contraction pencil, with no restriction on the characteristic.
Relative exactness for every pencil parameter forces exactness both on
the first kernel and on the first image. -/
theorem exactAt_kernel_image_of_pencil [Module.Finite K M]
    (a b : M →ₗ[K] M) (S T U : Submodule K M)
    (haST : ∀ w ∈ T, a w ∈ S) (haTU : ∀ w ∈ U, a w ∈ T)
    (hbST : ∀ w ∈ T, b w ∈ S) (hbTU : ∀ w ∈ U, b w ∈ T)
    (haa : ∀ w, a (a w) = 0) (hbb : ∀ w, b (b w) = 0)
    (hab : ∀ w, a (b w) = -b (a w)) {B : Submodule K M}
    (h0 : QuotientExactAt b (FirstKernel a S) (FirstKernel a T) B (FirstImage a T))
    (h1 : QuotientExactAt b (FirstKernel a T) (FirstKernel a U)
      (FirstImage a T) (FirstImage a U))
    (hex : ∀ c : K, ExactAt (b + c • a) S T) :
    ExactAt b (FirstKernel a S) (FirstKernel a T) ∧ ExactAt b (FirstImage a T) (FirstImage a U) := by
  let I₀ := FirstImage a T
  let I₁ := FirstImage a U
  let K₀ := FirstKernel a S
  let K₁ := FirstKernel a T
  let W := CycleSpace (b.comp a) T
  have haz (w : W) : b (a w) = 0 := (mem_cycleSpace.mp w.property).2
  have hwt (w : W) : (w : M) ∈ T := (mem_cycleSpace.mp w.property).1
  let p₀ : W →ₗ[K] CycleSpace b I₀ := (a.domRestrict W).codRestrict _
    (fun w => mem_cycleSpace.mpr ⟨Submodule.mem_map.mpr ⟨w,hwt w,rfl⟩,haz w⟩)
  have hb (w : W) : b w ∈ CycleSpace b K₀ :=
    mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr ⟨hbST w (hwt w),by rw [hab,haz,neg_zero]⟩,hbb w⟩
  let q₀ : W →ₗ[K] CycleSpace b K₀ := (b.domRestrict W).codRestrict _ hb
  let p := (Boundaries b I₀ I₁).mkQ.comp p₀
  let q := (Boundaries b K₀ K₁).mkQ.comp q₀
  let e := kernelImageHomologyEquiv a b S T U haST haTU haa hbb h0 h1
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y,rfl⟩ := (Boundaries b I₀ I₁).mkQ_surjective x
    obtain ⟨w,hw,hwy⟩ := Submodule.mem_map.mp (mem_cycleSpace.mp y.property).1
    have hz : b (a w) = 0 := hwy ▸ (mem_cycleSpace.mp y.property).2
    refine ⟨⟨w,mem_cycleSpace.mpr ⟨hw,hz⟩⟩,?_⟩
    exact congrArg (Boundaries b I₀ I₁).mkQ (Subtype.ext hwy)
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    intro w hw
    have hw' : (Boundaries b I₀ I₁).mkQ (p₀ w) = 0 := LinearMap.mem_ker.mp hw
    obtain ⟨z,hz,hzw⟩ := mem_boundaries.mp ((Submodule.Quotient.mk_eq_zero (Boundaries b I₀ I₁)).mp hw')
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    change b (a v) = a w at hzw
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero (Boundaries b K₀ K₁)).mpr
    apply mem_boundaries.mpr
    refine ⟨(w : M) + b v,mem_cycleSpace.mpr ⟨T.add_mem (hwt w) (hbTU v hv),?_⟩,?_⟩
    · rw [map_add,hab,hzw,add_neg_cancel]
    · change b ((w : M) + b v) = b w
      simp [hbb v]
  have hs : ∀ c : K, Function.Surjective (q + c • e.toLinearMap.comp p) := by
    intro c x
    obtain ⟨y,rfl⟩ := (Boundaries b K₀ K₁).mkQ_surjective x
    obtain ⟨hy,hyb⟩ := mem_cycleSpace.mp y.property
    obtain ⟨hyS,hya⟩ := mem_cycleSpace.mp hy
    have hcyc : (y : M) ∈ CycleSpace (b+c • a) S := by
      exact mem_cycleSpace.mpr ⟨hyS,by simp [hyb,hya]⟩
    obtain ⟨w,hw,hwy⟩ := hex c y hcyc
    have hz : b (a w) = 0 := by
      have hh := congrArg a hwy
      simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,haa,smul_zero,
        add_zero,hab,hya,neg_eq_zero] at hh
      exact hh
    let u : W := ⟨w,mem_cycleSpace.mpr ⟨hw,hz⟩⟩
    refine ⟨u,?_⟩
    change (Boundaries b K₀ K₁).mkQ (q₀ u) + c •
      e ((Boundaries b I₀ I₁).mkQ (p₀ u)) = (Boundaries b K₀ K₁).mkQ y
    let L : CycleSpace b I₀ →ₗ[K] CycleSpace b K₀ :=
      Submodule.inclusion (inf_le_inf_right _ (image_le_kernel haST haa))
    have hE : e ((Boundaries b I₀ I₁).mkQ (p₀ u)) =
        (Boundaries b K₀ K₁).mkQ (L (p₀ u)) := rfl
    rw [hE]
    calc
      _ = (Boundaries b K₀ K₁).mkQ (q₀ u + c • L (p₀ u)) := by rw [map_add,map_smul]
      _ = _ := congrArg (Boundaries b K₀ K₁).mkQ (Subtype.ext hwy)
  have hc := subsingleton_of_lifted_pencil p q e hp hk hs
  have hd : Subsingleton (HomologyAt b K₀ K₁) := ⟨fun x y => by
    rw [← e.apply_symm_apply x,← e.apply_symm_apply y, hc.elim (e.symm x) (e.symm y)]⟩
  exact ⟨(exactAt_iff_subsingleton _ _ _).mpr hd,(exactAt_iff_subsingleton _ _ _).mpr hc⟩

#print axioms exactAt_kernel_image_of_pencil
#print axioms subsingleton_of_lifted_pencil
#print axioms kernelImageHomologyEquiv

end HTTrees.ExactCover
