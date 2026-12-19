module

public import HTTrees.ExteriorTwoCovectors

@[expose] public section

namespace HTTrees.ExactCover

variable {K M : Type*} [Ring K] [AddCommGroup M] [Module K M]

def Stable (d : M →ₗ[K] M) (S : Submodule K M) : Prop :=
  ∀ x ∈ S, d x ∈ S

def ExactOn (d : M →ₗ[K] M) (S : Submodule K M) : Prop :=
  ∀ x ∈ S, d x = 0 → ∃ y ∈ S, d y = x

def CycleSpace (d : M →ₗ[K] M) (S : Submodule K M) : Submodule K M :=
  S ⊓ LinearMap.ker d

theorem mem_cycleSpace {d : M →ₗ[K] M} {S : Submodule K M} {x : M} :
    x ∈ CycleSpace d S ↔ x ∈ S ∧ d x = 0 := by
  simp [CycleSpace]

theorem stable_sup {d : M →ₗ[K] M} {S T : Submodule K M}
    (hS : Stable d S) (hT : Stable d T) : Stable d (S ⊔ T) := by
  intro x hx
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨d s, hS s hs, d t, hT t ht, rfl⟩

/-- If the intersection is exact, a cycle on the sum can be represented
as the sum of an actual cycle on each summand. -/
theorem cycleSpace_sup {d : M →ₗ[K] M} {S T : Submodule K M}
    (hsq : ∀ x, d (d x) = 0) (hS : Stable d S) (hT : Stable d T)
    (hST : ExactOn d (S ⊓ T)) :
    CycleSpace d (S ⊔ T) = CycleSpace d S ⊔ CycleSpace d T := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxST,hz⟩ := mem_cycleSpace.mp hx
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hxST
    have hst : d s + d t = 0 := by simpa using hz
    have he : d s = -d t := eq_neg_of_add_eq_zero_left hst
    have hdt : d s ∈ T := he ▸ T.neg_mem (hT t ht)
    obtain ⟨u,hu,hu'⟩ := hST (d s) ⟨hS s hs,hdt⟩ (hsq s)
    apply Submodule.mem_sup.mpr
    refine ⟨s-u, mem_cycleSpace.mpr ⟨S.sub_mem hs hu.1, by simp [hu']⟩,
      t+u, mem_cycleSpace.mpr ⟨T.add_mem ht hu.2, by rw [map_add, hu', he, add_neg_cancel]⟩, ?_⟩
    abel
  · intro hx
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨hs,hzs⟩ := mem_cycleSpace.mp hs
    obtain ⟨ht,hzt⟩ := mem_cycleSpace.mp ht
    exact mem_cycleSpace.mpr ⟨Submodule.mem_sup.mpr ⟨s,hs,t,ht,rfl⟩, by simp [hzs,hzt]⟩

/-- Acyclic gluing along an acyclic intersection. -/
theorem exact_sup {d : M →ₗ[K] M} {S T : Submodule K M}
    (hsq : ∀ x, d (d x) = 0) (hS : Stable d S) (hT : Stable d T)
    (hS' : ExactOn d S) (hT' : ExactOn d T) (hST : ExactOn d (S ⊓ T)) :
    ExactOn d (S ⊔ T) := by
  intro x hx hzx
  have hh : x ∈ CycleSpace d S ⊔ CycleSpace d T := by
    rw [← cycleSpace_sup hsq hS hT hST]
    exact mem_cycleSpace.mpr ⟨hx,hzx⟩
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hh
  obtain ⟨hs,hzs⟩ := mem_cycleSpace.mp hs
  obtain ⟨ht,hzt⟩ := mem_cycleSpace.mp ht
  obtain ⟨p,hp,hzp⟩ := hS' s hs hzs
  obtain ⟨q,hq,hzq⟩ := hT' t ht hzt
  exact ⟨p+q, Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩, by simp [hzp,hzq]⟩

theorem cycleSpace_inf (d : M →ₗ[K] M) (S T : Submodule K M) :
    CycleSpace d (S ⊓ T) = CycleSpace d S ⊓ CycleSpace d T := by
  ext x
  simp only [mem_cycleSpace, Submodule.mem_inf]
  tauto

theorem stable_cycleSpace {a b : M →ₗ[K] M} {S : Submodule K M}
    (hb : Stable b S) (hanti : ∀ x, a (b x) = -b (a x)) : Stable b (CycleSpace a S) := by
  intro x hx
  obtain ⟨hS,hzx⟩ := mem_cycleSpace.mp hx
  exact mem_cycleSpace.mpr ⟨hb x hS, by simp [hanti x,hzx]⟩

/-- Gluing exactness of b on the a-kernel: it additionally suffices that
the first operator is exact on the intersection. -/
theorem exact_second_on_sup_cycles {a b : M →ₗ[K] M} {S T : Submodule K M}
    (ha2 : ∀ x, a (a x) = 0) (hb2 : ∀ x, b (b x) = 0)
    (hanti : ∀ x, a (b x) = -b (a x))
    (haS : Stable a S) (haT : Stable a T) (hbS : Stable b S) (hbT : Stable b T)
    (haST : ExactOn a (S ⊓ T)) (hbS' : ExactOn b (CycleSpace a S))
    (hbT' : ExactOn b (CycleSpace a T)) (hbST' : ExactOn b (CycleSpace a (S ⊓ T))) :
    ExactOn b (CycleSpace a (S ⊔ T)) := by
  rw [cycleSpace_sup ha2 haS haT haST]
  rw [cycleSpace_inf] at hbST'
  exact exact_sup hb2 (stable_cycleSpace hbS hanti) (stable_cycleSpace hbT hanti) hbS' hbT' hbST'

#print axioms exact_second_on_sup_cycles

end HTTrees.ExactCover
