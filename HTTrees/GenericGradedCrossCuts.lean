module

public import HTTrees.GenericGradedFaceMeasures
public import HTTrees.GenericWedge
public import HTTrees.NearLexPairCut
public import HTTrees.NearLexBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Mₙ" => MatrixFunction ℚ (Fin n)
local notation "Lₙ" => CovectorField (Fin n)
local notation "Aₙ" => covectorGround (Fin n) 0

theorem rationalGradedFaces_card (X : Submodule ℚ (E ℚ Vₙ)) :
    (rationalGradedFaces X).card = Module.finrank ℚ X := by
  rw [rationalGradedFaces,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective),
    generic_pivot_dimension]

theorem rationalGradedFaces_mono {X Y : Submodule ℚ (E ℚ Vₙ)} (h : X≤Y) :
    rationalGradedFaces X⊆rationalGradedFaces Y :=
  Finset.image_subset_image (pivots_mono _ (Submodule.map_mono (Submodule.span_mono (Set.image_mono h))))

theorem rationalGradedFaces_cross {X Y : Submodule ℚ (E ℚ Vₙ)} (h : WedgeZero X Y) :
    ∀ A∈rationalGradedFaces X, ∀ B∈rationalGradedFaces Y, ¬Disjoint A B := by
  intro A hA B hB hAB
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hB
  apply generic_pivots_cross h hs ht
  exact Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp hAB
    (Finset.mem_image_of_mem Fin.val hx) (Finset.mem_image_of_mem Fin.val hy))

private theorem projectDegree_embedGround (k : ℕ) (u : E ℚ Vₙ) :
    projectDegree Mₙ k (embedGroundExterior u)=embedGroundExterior (projectDegree ℚ k u) := by
  apply (faceBasis (K:=Mₙ) (V:=Vₙ)).repr.injective
  ext s
  change faceCoeff (projectDegree Mₙ k (embedGroundExterior u)) s =
    faceCoeff (embedGroundExterior (projectDegree ℚ k u)) s
  rw [faceCoeff_projectDegree,faceCoeff_embedGroundExterior,faceCoeff_embedGroundExterior,
    faceCoeff_projectDegree]
  split <;> simp

theorem rationalGradedFaces_uniform {X : Submodule ℚ (E ℚ Vₙ)} (k : ℕ)
    (hX : ∀ x∈X, projectDegree ℚ k x=x) :
    ∀ s∈rationalGradedFaces X, s.card=k := by
  have H (u : E Mₙ Vₙ) (hu : u∈groundSpan X) : projectDegree Mₙ k u=u := by
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x,hx,rfl⟩ := hw
      rw [projectDegree_embedGround,hX x hx]
    | zero => simp
    | add z y _ _ hz hy => simp only [map_add,hz,hy]
    | smul c z _ hz => simp only [map_smul,hz]
  intro s hs
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  obtain ⟨u,⟨v,hv,rfl⟩,hl⟩ := mem_pivots.mp ht
  have E := projectDegree_matrixExterior (fun i j => matrixEntry ℚ i j) k v
  change projectDegree Mₙ k (genericExterior (K:=ℚ) v) =
    genericExterior (K:=ℚ) (projectDegree Mₙ k v) at E
  rw [H v hv] at E
  by_contra ht
  have hc := congrArg (fun z => faceCoeff z t) E
  rw [faceCoeff_projectDegree,if_neg ht] at hc
  exact hl.1 hc.symm

/-- Two wedge-annihilating rational subspaces admit an actual common
cross-lex cut on any compatible pair of ambient contraction systems. -/
theorem exterior_graded_cross_cut {p q : ℕ} (hp : 0<p) (hq : 0<q) (hn : p+q≤n)
    (U V : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (W Z : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hu : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i)
    (hv : ∀ i, scalarGroundSpan (Q:=Lₙ) (V.piece i)=Z.piece i)
    (hcU : ∀ b, U.contract b=contraction b) (hcV : ∀ b, V.contract b=contraction b)
    (hcW : ∀ b, W.contract b=contraction b) (hcZ : ∀ b, Z.contract b=contraction b)
    (hgW : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x)
    (hgZ : ∀ k x, x∈Z.piece k → projectDegree Lₙ k x=x)
    (hW : W.HasDepth Aₙ Finset.univ (p+q)) (hZ : Z.HasDepth Aₙ Finset.univ (p+q))
    {X Y : Submodule ℚ (E ℚ Vₙ)}
    (hX : X≤U.piece p) (hY : Y≤V.piece q)
    (hrX : ∀ x∈X, projectDegree ℚ p x=x) (hrY : ∀ y∈Y, projectDegree ℚ q y=y)
    (hXY : WedgeZero X Y) :
    ∃ s, QuotaAdmissibleCut p q s ∧
      (Module.finrank ℚ X : ℚ)≤quotaPrefixMass (shiftedNormalized (covectorGradedFaces W) (p+q)) p q s ∧
      (Module.finrank ℚ Y : ℚ)≤quotaPrefixMass (shiftedNormalized (covectorGradedFaces Z) (p+q)) q p (1-s) := by
  have HE := covectorGradedFaces_eq_rational U W hu
  have HF := covectorGradedFaces_eq_rational V Z hv
  obtain ⟨s,hs,hx,hy⟩ := shifted_crossLex_admissible_cut hp hq
    (HE.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction U hcU))
    (HE.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend W hcW hgW hn hW)
    (HF.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction V hcV))
    (HF.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend Z hcZ hgZ hn hZ)
    (HE.symm ▸ rationalGradedFaces_mono (hX.trans (le_iSup U.piece p)))
    (HF.symm ▸ rationalGradedFaces_mono (hY.trans (le_iSup V.piece q)))
    (rationalGradedFaces_shifted X) (rationalGradedFaces_shifted Y)
    (rationalGradedFaces_uniform p hrX) (rationalGradedFaces_uniform q hrY)
    (rationalGradedFaces_cross hXY)
  rw [rationalGradedFaces_card] at hx hy
  exact ⟨s,hs,hx,hy⟩

theorem exterior_graded_near_cross_cut {p q : ℕ} (hp : 0<p) (hq : 0<q) (hn : p+q-1≤n)
    (U V : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (W Z : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hu : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i)
    (hv : ∀ i, scalarGroundSpan (Q:=Lₙ) (V.piece i)=Z.piece i)
    (hcU : ∀ b, U.contract b=contraction b) (hcV : ∀ b, V.contract b=contraction b)
    (hcW : ∀ b, W.contract b=contraction b) (hcZ : ∀ b, Z.contract b=contraction b)
    (hgW : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x)
    (hgZ : ∀ k x, x∈Z.piece k → projectDegree Lₙ k x=x)
    (hW : W.HasDepth Aₙ Finset.univ (p+q-1)) (hZ : Z.HasDepth Aₙ Finset.univ (p+q-1))
    {X Y : Submodule ℚ (E ℚ Vₙ)}
    (hX : X≤U.piece p) (hY : Y≤V.piece q)
    (hrX : ∀ x∈X, projectDegree ℚ p x=x) (hrY : ∀ y∈Y, projectDegree ℚ q y=y)
    (hXY : WedgeZero X Y) :
    let A := shiftedNormalized (covectorGradedFaces W) (p+q-1)
    let B := shiftedNormalized (covectorGradedFaces Z) (p+q-1)
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X : ℚ)≤quotaPrefixMass A p (q-1) s+coeff 0 A*((p+q-1).choose p : ℚ) ∧
      (Module.finrank ℚ Y : ℚ)≤quotaPrefixMass B q (p-1) (1-s)+coeff 0 B*((p+q-1).choose q : ℚ) := by
  have HE := covectorGradedFaces_eq_rational U W hu
  have HF := covectorGradedFaces_eq_rational V Z hv
  obtain ⟨s,h0,h1,hx,hy⟩ := shifted_nearLex_count hp hq
    (HE.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction U hcU))
    (HE.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend W hcW hgW hn hW)
    (HF.symm ▸ rationalGradedFaces_downward _ (graded_total_stable_contraction V hcV))
    (HF.symm ▸ rationalGradedFaces_shifted _) (covectorGradedFaces_extend Z hcZ hgZ hn hZ)
    (HE.symm ▸ rationalGradedFaces_mono (hX.trans (le_iSup U.piece p)))
    (HF.symm ▸ rationalGradedFaces_mono (hY.trans (le_iSup V.piece q)))
    (rationalGradedFaces_shifted X) (rationalGradedFaces_shifted Y)
    (rationalGradedFaces_uniform p hrX) (rationalGradedFaces_uniform q hrY)
    (rationalGradedFaces_cross hXY)
  rw [rationalGradedFaces_card] at hx hy
  exact ⟨s,h0,h1,hx,hy⟩

#print axioms exterior_graded_cross_cut
#print axioms exterior_graded_near_cross_cut

end HTTrees.Exterior
