module

public import HTTrees.RankTransition

@[expose] public section

namespace HTTrees

variable {F A B P Q : Type*} [Field F]
  [AddCommGroup A] [Module F A] [Module.Finite F A]
  [AddCommGroup B] [Module F B] [Module.Finite F B]
  [AddCommGroup P] [Module F P] [Module.Finite F P]
  [AddCommGroup Q] [Module F Q] [Module.Finite F Q]

/-- The two components of a contraction after adding a coordinate:
the original image and the contribution from deleting that coordinate. -/
def triangularContraction (e : A →ₗ[F] P) (c : B →ₗ[F] P) (d : B →ₗ[F] Q) :
    A × B →ₗ[F] P × Q :=
  (e.coprod c).prod (d.comp (LinearMap.snd F A B))

@[simp] theorem triangularContraction_apply (e : A →ₗ[F] P) (c : B →ₗ[F] P)
    (d : B →ₗ[F] Q) (a : A) (b : B) :
    triangularContraction e c d (a,b)=(e a+c b,d b) := rfl

/-- Exact projected-image rank. The zero-second-component image is
precisely the old first image plus the new image of the second kernel. -/
theorem triangularContraction_rank (e : A →ₗ[F] P) (c : B →ₗ[F] P) (d : B →ₗ[F] Q) :
    Module.finrank F (triangularContraction e c d).range =
      Module.finrank F d.range + Module.finrank F (e.range ⊔ d.ker.map c : Submodule F P) := by
  let T := triangularContraction e c d
  let p := (LinearMap.snd F P Q).domRestrict T.range
  have E1 : p.range = d.range := by
    ext y
    constructor
    · rintro ⟨⟨z,hz⟩,rfl⟩
      obtain ⟨⟨a,b⟩,rfl⟩ := LinearMap.mem_range.mp hz
      exact LinearMap.mem_range_self d b
    · rintro ⟨b,rfl⟩
      exact ⟨⟨T (0,b),LinearMap.mem_range_self _ _⟩,rfl⟩
  let S := ((LinearMap.fst F P Q).domRestrict T.range).domRestrict p.ker
  have ES : ∀ x : p.ker, ((x.val : T.range).val).2=0 := fun x => x.property
  have HS : Function.Injective S := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext he
    exact (ES x).trans (ES y).symm
  have E2 : S.range = e.range ⊔ d.ker.map c := by
    ext x
    constructor
    · rintro ⟨⟨⟨z,hz⟩,hp⟩,rfl⟩
      obtain ⟨⟨a,b⟩,rfl⟩ := LinearMap.mem_range.mp hz
      apply Submodule.mem_sup.mpr
      refine ⟨e a,LinearMap.mem_range_self e a,c b,?_,rfl⟩
      exact ⟨b,hp,rfl⟩
    · intro hx
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨⟨⟨T (a,b),LinearMap.mem_range_self _ _⟩,hb⟩,rfl⟩
  have h := p.finrank_range_add_finrank_ker
  rw [E1,(LinearEquiv.ofInjective S HS).finrank_eq,E2] at h
  exact h.symm

theorem finrank_sup_cut {X V L : Submodule F P} (hV : V≤L) :
    Module.finrank F (X ⊔ V : Submodule F P) + Module.finrank F (X ⊓ L : Submodule F P) =
      Module.finrank F X + Module.finrank F ((X ⊓ L) ⊔ V : Submodule F P) := by
  have E : (X ⊓ L) ⊓ V = X ⊓ V := by rw [inf_assoc,inf_eq_right.mpr hV]
  have H := Submodule.finrank_sup_add_finrank_inf_eq X V
  have H' := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ L) V
  rw [E] at H'
  omega

/-- Abstract rank identities of (T3), including the correction
where only the image in the link can meet the new kernel. -/
theorem triangularContraction_T3 (e : A →ₗ[F] P) (c : B →ₗ[F] P) (d : B →ₗ[F] Q)
    (L : Submodule F P) (hV : d.ker.map c≤L) :
    let X := e.range
    let V := d.ker.map c
    let X0 := X ⊓ L
    let y := Module.finrank F d.range
    let w := Module.finrank F e.ker
    let x0 := Module.finrank F X0
    let x1 := Module.finrank F X - x0
    let v := Module.finrank F d.ker
    let u := Module.finrank F (X0 ⊔ V : Submodule F P)
    let i := Module.finrank F (X0 ⊓ V : Submodule F P)
    (Module.finrank F A + Module.finrank F B = y+w+x1+x0+v) ∧
    (x0 + Module.finrank F V = u+i) ∧
    (Module.finrank F (triangularContraction e 0 d).range = y+x1+x0) ∧
    (Module.finrank F (triangularContraction e c d).range = y+x1+u) := by
  dsimp only
  have Ha := e.finrank_range_add_finrank_ker
  have Hb := d.finrank_range_add_finrank_ker
  have Hx := Submodule.finrank_mono (inf_le_left : e.range ⊓ L ≤ e.range)
  refine ⟨by omega,(Submodule.finrank_sup_add_finrank_inf_eq _ _).symm,?_,?_⟩
  · rw [triangularContraction_rank,Submodule.map_zero,sup_bot_eq]
    omega
  · have Hcut := finrank_sup_cut (X:=e.range) hV
    rw [triangularContraction_rank]
    omega

#print axioms triangularContraction_rank
#print axioms triangularContraction_T3

end HTTrees
