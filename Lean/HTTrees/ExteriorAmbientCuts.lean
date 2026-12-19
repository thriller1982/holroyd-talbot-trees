module

public import HTTrees.GenericGradedCrossCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic Cardinal
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)
local notation "Aₙ" => covectorGround (Fin n) 0

/-- Rational pieces for simultaneous shifting and the compatible
scalar-extended pieces on which the depth test is available. -/
structure ExteriorAmbient (n : ℕ) where
  rational : GradedContractionSystem ℚ (Fin n) (E ℚ (Fin n))
  extended : GradedContractionSystem (CovectorField (Fin n)) (Fin n) (E (CovectorField (Fin n)) (Fin n))
  scalar : ∀ i, scalarGroundSpan (rational.piece i)=extended.piece i
  rationalContract : ∀ a, rational.contract a=contraction a
  extendedContract : ∀ a, extended.contract a=contraction a
  rationalGrade : ∀ i x, x∈rational.piece i → projectDegree ℚ i x=x
  extendedGrade : ∀ i x, x∈extended.piece i → projectDegree (CovectorField (Fin n)) i x=x

namespace ExteriorAmbient

noncomputable def forestKernel (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) : ExteriorAmbient n where
  rational := rationalForestKernel G D a
  extended := covectorForestKernel G D a
  scalar := scalarForestKernel_piece G D a
  rationalContract := fun _ => rfl
  extendedContract := fun _ => rfl
  rationalGrade := fun i _ hx => projectDegree_eq_self G D i (mem_cycleSpace.mp hx).1
  extendedGrade := fun i _ hx => projectDegree_eq_self G D i (mem_cycleSpace.mp hx).1

noncomputable def forestImage (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) : ExteriorAmbient n where
  rational := rationalForestImage G D a
  extended := covectorForestImage G D a
  scalar := scalarForestImage_piece G D a
  rationalContract := fun _ => rfl
  extendedContract := fun _ => rfl
  rationalGrade := by
    rintro i x ⟨z,hz,rfl⟩
    exact projectDegree_eq_self G D i (contraction_mem_degreeSpace G D a i hz)
  extendedGrade := by
    rintro i x ⟨z,hz,rfl⟩
    exact projectDegree_eq_self G D i (contraction_mem_degreeSpace G D _ i hz)

noncomputable def sup (A B : ExteriorAmbient n) : ExteriorAmbient n where
  rational := A.rational.sup B.rational (LinearMap.ext (fun a =>
    (A.rationalContract a).trans (B.rationalContract a).symm))
  extended := A.extended.sup B.extended (LinearMap.ext (fun a =>
    (A.extendedContract a).trans (B.extendedContract a).symm))
  scalar := by
    intro k
    change scalarGroundSpan (A.rational.piece k ⊔ B.rational.piece k) =
      A.extended.piece k ⊔ B.extended.piece k
    rw [scalarGroundSpan_sup,A.scalar,B.scalar]
  rationalContract := A.rationalContract
  extendedContract := A.extendedContract
  rationalGrade := by
    intro k x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,A.rationalGrade _ _ hu,B.rationalGrade _ _ hv]
  extendedGrade := by
    intro k x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,A.extendedGrade _ _ hu,B.extendedGrade _ _ hv]

def HasDepth (A : ExteriorAmbient n) (d : ℕ) : Prop := A.extended.HasDepth Aₙ Finset.univ d

theorem depth_mono (A : ExteriorAmbient n) {e d : ℕ} (he : e≤d) (hd : A.HasDepth d) :
    A.HasDepth e := by
  intro b j hj ht
  have H : (((Finset.univ : Finset Vₙ).card-d+j : ℕ) : Cardinal) ≤
      (((Finset.univ : Finset Vₙ).card-e+j : ℕ) : Cardinal) := by
    exact_mod_cast (show (Finset.univ : Finset Vₙ).card-d+j≤(Finset.univ : Finset Vₙ).card-e+j by omega)
  exact hd b j (by omega) (H.trans_lt ht)

noncomputable def normalization (A : ExteriorAmbient n) (m : ℕ) : ℚ⟦X⟧ :=
  shiftedNormalized (covectorGradedFaces A.extended) m

noncomputable def cutMass (A : ExteriorAmbient n) (p q : ℕ) (s : ℚ) : ℚ :=
  quotaPrefixMass (A.normalization (p+q)) p q s

noncomputable def cutError (A : ExteriorAmbient n) (p q : ℕ) : ℚ :=
  coeff 0 (A.normalization (p+q))*((p+q).choose p : ℚ)

theorem normalization_nonneg (A : ExteriorAmbient n) {d : ℕ} (hd : d≤n) (H : A.HasDepth d) :
    CoeffNN (A.normalization d) := by
  have E := covectorGradedFaces_eq_rational A.rational A.extended A.scalar
  exact shiftedNormalized_coeffNN
    (E.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction _ A.rationalContract))
    (E.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend _
      A.extendedContract A.extendedGrade hd H)

theorem cutMass_mono (A : ExteriorAmbient n) {p q : ℕ} (hd : p+q≤n) (H : A.HasDepth (p+q)) :
    Monotone (A.cutMass p q) :=
  quotaPrefixMass_mono (A.normalization_nonneg hd H) _ _

theorem cutError_nonneg (A : ExteriorAmbient n) {p q : ℕ} (hd : p+q≤n) (H : A.HasDepth (p+q)) :
    0≤A.cutError p q := mul_nonneg (A.normalization_nonneg hd H 0) (by positivity)

theorem cross_cut (A B : ExteriorAmbient n) {p q : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q≤n)
    (hA : A.HasDepth (p+q)) (hB : B.HasDepth (p+q))
    {X Y : Submodule ℚ (E ℚ Vₙ)} (hX : X≤A.rational.piece p) (hY : Y≤B.rational.piece q)
    (hXY : WedgeZero X Y) :
    ∃ s, QuotaAdmissibleCut p q s ∧
      (Module.finrank ℚ X : ℚ)≤A.cutMass p q s ∧ (Module.finrank ℚ Y : ℚ)≤B.cutMass q p (1-s) := by
  obtain ⟨s,hs,hx,hy⟩ := exterior_graded_cross_cut hp hq hd A.rational B.rational
    A.extended B.extended A.scalar B.scalar A.rationalContract B.rationalContract A.extendedContract
    B.extendedContract A.extendedGrade B.extendedGrade hA hB hX hY
    (fun x hx => A.rationalGrade p x (hX hx)) (fun y hy => B.rationalGrade q y (hY hy)) hXY
  exact ⟨s,hs,hx,by simpa only [cutMass,normalization,add_comm q p] using hy⟩

theorem near_cross_cut (A B : ExteriorAmbient n) {p q : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q-1≤n)
    (hA : A.HasDepth (p+q-1)) (hB : B.HasDepth (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)} (hX : X≤A.rational.piece p) (hY : Y≤B.rational.piece q)
    (hXY : WedgeZero X Y) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤A.cutMass p (q-1) s+A.cutError p (q-1) ∧
      (Module.finrank ℚ Y : ℚ)≤B.cutMass q (p-1) (1-s)+B.cutError q (p-1) := by
  obtain ⟨s,h0,h1,hx,hy⟩ := exterior_graded_near_cross_cut hp hq hd A.rational B.rational
    A.extended B.extended A.scalar B.scalar A.rationalContract B.rationalContract A.extendedContract
    B.extendedContract A.extendedGrade B.extendedGrade hA hB hX hY
    (fun x hx => A.rationalGrade p x (hX hx)) (fun y hy => B.rationalGrade q y (hY hy)) hXY
  exact ⟨s,h0,h1,by simpa only [cutMass,cutError,normalization,show p+(q-1)=p+q-1 by omega] using hx,
    by simpa only [cutMass,cutError,normalization,show q+(p-1)=p+q-1 by omega] using hy⟩

end ExteriorAmbient

#print axioms ExteriorAmbient.cross_cut
#print axioms ExteriorAmbient.near_cross_cut

end HTTrees.Exterior
