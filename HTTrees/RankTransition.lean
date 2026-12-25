module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees

variable {F X Y P Q : Type*} [Field F]
  [AddCommGroup X] [Module F X] [Module.Finite F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]

/-- Restricting the input to the kernel of a projection costs at most
the dimension of that projection. This does not assume a coordinate split. -/
theorem rank_le_projection_add_restriction (p : X →ₗ[F] P) (g : X →ₗ[F] Y) :
    Module.finrank F (LinearMap.range g) ≤
      Module.finrank F (LinearMap.range p) + Module.finrank F ((LinearMap.ker p).map g) := by
  let gK := g.domRestrict p.ker
  have K : gK.ker = g.ker.comap p.ker.subtype := by
    ext x
    simp [gK]
  have hsub : Module.finrank F gK.ker ≤ Module.finrank F g.ker := by
    rw [K]
    let j : (g.ker.comap p.ker.subtype) →ₗ[F] g.ker :=
      p.ker.subtype.restrict (fun _ hx => hx)
    exact LinearMap.finrank_le_finrank_of_injective (f := j) (fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : g.ker => (z : X)) h)))
  have h₁ := p.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := gK.finrank_range_add_finrank_ker
  change Module.finrank F (LinearMap.range (g.domRestrict p.ker)) + _ = _ at h₃
  rw [LinearMap.range_domRestrict] at h₃
  omega

/-- A projected image and an image known to lie in its projection
kernel give a lower bound for the old contraction rank. -/
theorem projected_rank_add_restriction_le (p : X →ₗ[F] P) (q : Y →ₗ[F] Q) (f : X →ₗ[F] Y)
    (h : ∀ x ∈ p.ker, q (f x) = 0) :
    Module.finrank F (LinearMap.range (q.comp f)) + Module.finrank F (p.ker.map f) ≤
      Module.finrank F (LinearMap.range f) := by
  let qF := q.domRestrict f.range
  have hsurj : Function.Surjective f.rangeRestrict := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hy
    exact ⟨x,Subtype.ext hx⟩
  let inst : Module.Finite F f.range := Module.Finite.of_surjective _ hsurj
  have he : LinearMap.range qF = LinearMap.range (q.comp f) := by
    change LinearMap.range (q.domRestrict f.range) = _
    rw [LinearMap.range_domRestrict,LinearMap.range_comp]
  have hsub : p.ker.map f ≤ f.range := by
    rintro y ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self f x
  let i : (p.ker.map f) →ₗ[F] qF.ker :=
    (Submodule.inclusion hsub).codRestrict qF.ker (by
      rintro ⟨y,⟨x,hx,rfl⟩⟩
      exact LinearMap.mem_ker.mpr (h x hx))
  have hi : Function.Injective i := fun x y h =>
    Subtype.ext (congrArg (fun z : qF.ker => (z.val : Y)) h)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := qF.finrank_range_add_finrank_ker
  rw [he] at h₂
  omega

/-- The two rank bounds used in (J6). The new contraction need only agree
with the old one on the kernel of the occupancy projection. -/
theorem contraction_rank_transition (p : X →ₗ[F] P) (q : Y →ₗ[F] Q) (f g : X →ₗ[F] Y)
    (hproj : ∀ x ∈ p.ker, q (f x) = 0)
    (hagree : ∀ x ∈ p.ker, f x = g x) :
    (Module.finrank F (LinearMap.range (q.comp f)) + Module.finrank F (p.ker.map f) ≤
      Module.finrank F f.range) ∧
    (Module.finrank F g.range ≤
      Module.finrank F p.range + Module.finrank F (p.ker.map f)) := by
  refine ⟨projected_rank_add_restriction_le p q f hproj,?_⟩
  have he : p.ker.map g = p.ker.map f := by
    ext y
    simp only [Submodule.mem_map]
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,(hagree x hx).trans he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,(hagree x hx).symm.trans he⟩⟩
  rw [← he]
  exact rank_le_projection_add_restriction p g

#print axioms contraction_rank_transition

end HTTrees
